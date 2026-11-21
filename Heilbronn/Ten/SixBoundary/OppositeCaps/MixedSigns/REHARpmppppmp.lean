module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmppp

/-! The scalar contradiction of the HA/RE route Rpmppppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppppmp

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

open MixedSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (3,7,5) false, Bracket.fact (7,9,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) true, Bracket.fact (3,7,9) false, Bracket.fact (1,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2743085192729/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((8803475957931/251000000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-81929881/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((74281782819/6902500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1783559391781/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-112397/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((321228242283/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-3635903483219/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((4419087479447/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩]) ht9 (by rfl)
  let tb20 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: tb17
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht17 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb21 := (Bracket.fact (9,2,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨689, false, (10270321702988577/15750250000000000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨369, false, (38776082281827/62750000000000)⟩, ⟨139, false, (6629373901369/10040000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨17, false, (128252943/251000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22562911/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (6,8,9) true (10270321702988577/15750250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 6 8 9 true
              [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((10270321702988577/15750250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,8) true (15029365859/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 1 6 8 true
              [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((15029365859/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (38776082281827/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((38776082281827/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (6629373901369/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((6629373901369/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (26152696417/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((26152696417/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (128252943/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((128252943/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (26405392173/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((26405392173/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52244304203/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52244304203/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (62423403/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((62423403/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (26010428613/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26010428613/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (141943953/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((141943953/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (35781483568103/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-35781483568103/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (32144831328029/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-32144831328029/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (22562911/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-22562911/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (26908104513/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-26908104513/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5490071387/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5490071387/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,1,8⟩
def clause : Clause := [[(-1,[23, 18]), (-1,[12, 38]), (1,[28, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,1,9⟩
def clause : Clause := [[(-1,[23, 19]), (-1,[12, 39]), (1,[29, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,1,6,7,8⟩
def clause : Clause := [[(-1,[16, 78]), (1,[17, 68]), (-1,[18, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,1,9⟩
def clause : Clause := [[(-1,[23, 129]), (-1,[12, 239]), (1,[29, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,1,7,9⟩
def clause : Clause := [[(-1,[13, 379]), (1,[37, 139]), (-1,[39, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,1,7,9⟩
def clause : Clause := [[(-1,[134, 379]), (1,[347, 139]), (-1,[349, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(1,[37, 179]), (-1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,2,3,1⟩
def clause : Clause := [[(-1,[28, 138]), (1,[38, 128]), (-1,[18, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,1,6,7⟩
def clause : Clause := [[(-1,[18, 678]), (-1,[68, 178]), (1,[78, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(1,[18, 789]), (-1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,5,1,6,7⟩
def clause : Clause := [[(-1,[158, 678]), (-1,[568, 178]), (1,[578, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 5 7 9
def clause : Clause := [[(-1,[257, 49]), (1,[579, 24]), (-1,[279, 45]), (-1,[259, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (-1,[135, 47]), (1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 9 2 3 1 6
def clause : Clause := [[(-1,[123, 69]), (1,[136, 29]), (-1,[126, 39]), (-1,[236, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 2 3 0 7 8 9
def clause : Clause := [[(-1,[78, 239]), (-1,[789, 23]), (1,[89, 237]), (-1,[79, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (1,[147, 25]), (-1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 5 0 4 7 9
def clause : Clause := [[(-1,[47, 259]), (1,[479, 25]), (-1,[79, 245]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (1,[469, 12]), (-1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 6 0 3 1 9
def clause : Clause := [[(1,[13, 269]), (-1,[139, 26]), (-1,[19, 236]), (-1,[39, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(-1,[67, 139]), (1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 8 0 2 1 6
def clause : Clause := [[(1,[12, 368]), (-1,[126, 38]), (-1,[16, 238]), (-1,[26, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 9 4 6 7 8
def clause : Clause := [[(-1,[467, 389]), (-1,[678, 349]), (1,[478, 369]), (-1,[468, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 6 0 2 3 9
def clause : Clause := [[(-1,[23, 169]), (-1,[239, 16]), (-1,[39, 126]), (1,[29, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 0 2 3 9
def clause : Clause := [[(-1,[23, 189]), (-1,[239, 18]), (1,[39, 128]), (-1,[29, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 0 2 1 8
def clause : Clause := [[(-1,[12, 678]), (-1,[128, 67]), (1,[18, 267]), (-1,[28, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 8 0 3 7 9
def clause : Clause := [[(1,[37, 689]), (-1,[379, 68]), (-1,[79, 368]), (-1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (0,2,3,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (1,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := earSupportTerms (9,5,4,8,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (1,6,8) 7
def clause : Clause := [[(1,[168]), (-1,[167]), (-1,[678]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨0,2,5,6,9⟩
def clause : Clause := [[(-1,[25, 69]), (1,[26, 59]), (-1,[29, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨9,0,3,1,7⟩
def clause : Clause := [[(1,[39, 179]), (-1,[19, 379]), (-1,[79, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(1,[39, 789]), (-1,[79, 389]), (-1,[89, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (-1,[589, 47]), (1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 9 5 1 6 8
def clause : Clause := [[(1,[156, 89]), (-1,[168, 59]), (-1,[568, 19]), (-1,[158, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (1,[57, 134]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(-1,[58, 379]), (-1,[589, 37]), (1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 7 8 0 2 3 9
def clause : Clause := [[(-1,[23, 789]), (-1,[239, 78]), (1,[39, 278]), (-1,[29, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (1,[369]), (-1,[139]), (1,[169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.supportPent (9,5,4,7,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.supportPent (8,3,2,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.supportPent (3,8,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(-1,[67, 389]), (-1,[678, 39]), (1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(1,[35, 479]), (-1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 1 7 0 2 3 9
def clause : Clause := [[(-1,[23, 179]), (-1,[239, 17]), (1,[39, 127]), (-1,[29, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 6 7 2 3 4 8
def clause : Clause := [[(-1,[234, 678]), (-1,[348, 267]), (1,[248, 367]), (-1,[238, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 6 8 3 5 7 9
def clause : Clause := [[(1,[357, 689]), (-1,[579, 368]), (-1,[379, 568]), (-1,[359, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 7 9 2 3 4 8
def clause : Clause := [[(1,[234, 789]), (-1,[348, 279]), (-1,[248, 379]), (-1,[238, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(1,[36, 79]), (-1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(1,[35, 147]), (-1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨3,2,4,6,8⟩
def clause : Clause := [[(1,[234, 368]), (-1,[236, 348]), (-1,[238, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(1,[36, 569]), (-1,[56, 369]), (-1,[69, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 9) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 9 5 4 8 0 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,0) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,7,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,6,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 73], ⟨367, false, (57353/250000)⟩⟩, ⟨.polynomial 1, [20, 71, 45], ⟨37, false, (228631/500000)⟩⟩, ⟨.polynomial 2, [93, 77, 92, 89, 23], ⟨28, true, (68553/500000)⟩⟩, ⟨.polynomial 3, [94, 77, 93, 89, 24], ⟨29, true, (153241/500000)⟩⟩, ⟨.polynomial 3, [95, 78, 94, 90, 28], ⟨13, true, (357683/1000000)⟩⟩, ⟨.polynomial 4, [93, 77, 91, 84, 19], ⟨36, true, (172429/1000000)⟩⟩, ⟨.polynomial 5, [83, 77, 81, 79, 19], ⟨68, true, (143239/1000000)⟩⟩, ⟨.polynomial 6, [98, 62, 97, 72, 31], ⟨123, true, (7647/50000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (7647/50000)⟩, ⟨68, true, (143239/1000000)⟩, ⟨36, true, (172429/1000000)⟩, ⟨13, true, (357683/1000000)⟩, ⟨29, true, (153241/500000)⟩, ⟨28, true, (68553/500000)⟩, ⟨37, false, (228631/500000)⟩, ⟨367, false, (57353/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [3, 52, 94, 55, 11], ⟨37, true, (237/1600)⟩⟩, ⟨.polynomial 8, [62, 55, 60, 58, 15], ⟨358, true, (47757/500000)⟩⟩, ⟨.polynomial 9, [62, 54, 60, 57, 13], ⟨347, true, (4969/50000)⟩⟩, ⟨.polynomial 10, [62, 56, 61, 57, 17], ⟨389, true, (55567/500000)⟩⟩, ⟨.polynomial 11, [102, 57, 86, 4, 33], ⟨129, true, (139493/1000000)⟩⟩, ⟨.polynomial 12, [88, 49, 87, 50, 29], ⟨189, true, (137967/1000000)⟩⟩, ⟨.polynomial 13, [90, 58, 84, 61, 12], ⟨179, true, (7093/62500)⟩⟩, ⟨.polynomial 14, [12, 61, 90, 81, 23], ⟨38, true, (61907/500000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (61907/500000)⟩, ⟨179, true, (7093/62500)⟩, ⟨189, true, (137967/1000000)⟩, ⟨129, true, (139493/1000000)⟩, ⟨389, true, (55567/500000)⟩, ⟨347, true, (4969/50000)⟩, ⟨358, true, (47757/500000)⟩, ⟨37, true, (237/1600)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [97, 49, 85, 58, 31], ⟨489, true, (103239/1000000)⟩⟩, ⟨.polynomial 16, [92, 45, 10, 46, 18], ⟨78, true, (32639/200000)⟩⟩, ⟨.polynomial 17, [0, 4, 87, 47, 30], ⟨789, true, (3613/31250)⟩⟩, ⟨.polynomial 18, [56, 47, 53, 48, 20], ⟨578, true, (109957/1000000)⟩⟩, ⟨.polynomial 19, [98, 3, 89, 61, 37], ⟨589, true, (111357/1000000)⟩⟩, ⟨.polynomial 20, [79, 101, 75, 106, 78, 103, 48], ⟨579, true, (98699/1000000)⟩⟩, ⟨.polynomial 21, [75, 98, 65, 13, 71, 104, 28], ⟨57, true, (58193/500000)⟩⟩, ⟨.polynomial 22, [15, 95, 79, 109, 90, 97, 47], ⟨136, true, (6183/40000)⟩⟩]
def state2 : List Endpoint := [⟨136, true, (6183/40000)⟩, ⟨57, true, (58193/500000)⟩, ⟨579, true, (98699/1000000)⟩, ⟨589, true, (111357/1000000)⟩, ⟨578, true, (109957/1000000)⟩, ⟨789, true, (3613/31250)⟩, ⟨78, true, (32639/200000)⟩, ⟨489, true, (103239/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [87, 96, 80, 104, 86, 98, 48], ⟨146, true, (8611/50000)⟩⟩, ⟨.polynomial 24, [85, 97, 81, 103, 84, 99, 49], ⟨156, true, (29967/200000)⟩⟩, ⟨.polynomial 25, [8, 91, 7, 117, 96, 92, 37], ⟨237, true, (93817/1000000)⟩⟩, ⟨.polynomial 26, [111, 85, 103, 91, 109, 87, 53], ⟨147, true, (30033/200000)⟩⟩, ⟨.polynomial 27, [110, 85, 98, 92, 108, 86, 54], ⟨479, true, (5607/40000)⟩⟩, ⟨.polynomial 28, [112, 16, 101, 92, 109, 85, 54], ⟨469, true, (9739/50000)⟩⟩, ⟨.polynomial 29, [75, 119, 104, 97, 116, 86, 51], ⟨269, true, (150211/1000000)⟩⟩, ⟨.polynomial 30, [110, 76, 103, 80, 109, 7, 52], ⟨569, true, (35859/200000)⟩⟩]
def state3 : List Endpoint := [⟨569, true, (35859/200000)⟩, ⟨269, true, (150211/1000000)⟩, ⟨469, true, (9739/50000)⟩, ⟨479, true, (5607/40000)⟩, ⟨147, true, (30033/200000)⟩, ⟨237, true, (93817/1000000)⟩, ⟨156, true, (29967/200000)⟩, ⟨146, true, (8611/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [105, 77, 102, 8, 104, 79, 53], ⟨679, true, (117763/1000000)⟩⟩, ⟨.polynomial 32, [89, 17, 110, 99, 122, 79, 58], ⟨368, true, (106391/1000000)⟩⟩, ⟨.polynomial 33, [73, 22, 62, 84, 72, 78, 36], ⟨478, true, (48631/500000)⟩⟩, ⟨.polynomial 34, [126, 65, 100, 112, 121, 91, 59], ⟨136, true, (87653/500000)⟩⟩, ⟨.polynomial 35, [127, 22, 101, 111, 32, 82, 55], ⟨128, true, (176039/500000)⟩⟩, ⟨.polynomial 36, [127, 65, 0, 110, 34, 69, 49], ⟨267, true, (23719/250000)⟩⟩, ⟨.polynomial 37, [82, 31, 108, 4, 124, 66, 38], ⟨37, true, (164929/1000000)⟩⟩, ⟨.polynomial 38, [128, 111, 8], ⟨29, true, (336211/1000000)⟩⟩]
def state4 : List Endpoint := [⟨29, true, (336211/1000000)⟩, ⟨37, true, (164929/1000000)⟩, ⟨267, true, (23719/250000)⟩, ⟨128, true, (176039/500000)⟩, ⟨136, true, (87653/500000)⟩, ⟨478, true, (48631/500000)⟩, ⟨368, true, (106391/1000000)⟩, ⟨679, true, (117763/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨29, true, (336211/1000000)⟩, ⟨37, true, (164929/1000000)⟩, ⟨267, true, (23719/250000)⟩, ⟨136, true, (87653/500000)⟩, ⟨478, true, (48631/500000)⟩, ⟨679, true, (117763/1000000)⟩, ⟨569, true, (35859/200000)⟩, ⟨469, true, (9739/50000)⟩, ⟨479, true, (5607/40000)⟩, ⟨147, true, (30033/200000)⟩, ⟨237, true, (93817/1000000)⟩, ⟨156, true, (29967/200000)⟩, ⟨146, true, (8611/50000)⟩, ⟨57, true, (58193/500000)⟩, ⟨579, true, (98699/1000000)⟩, ⟨589, true, (111357/1000000)⟩, ⟨578, true, (109957/1000000)⟩, ⟨789, true, (3613/31250)⟩, ⟨78, true, (32639/200000)⟩, ⟨38, true, (61907/500000)⟩, ⟨179, true, (7093/62500)⟩, ⟨389, true, (55567/500000)⟩, ⟨347, true, (4969/50000)⟩, ⟨358, true, (47757/500000)⟩, ⟨36, true, (172429/1000000)⟩, ⟨28, true, (68553/500000)⟩, ⟨367, false, (57353/250000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨139, false, (6629373901369/10040000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22562911/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 28, 29, 30, 34, 37, 39, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 75, 76, 77, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 101, 103, 104, 106, 108, 109, 112, 113, 114, 115, 116, 117, 119, 122, 123, 125, 126, 128, 129, 130, 131] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [1, 88, 22], ⟨34, true, (357309/1000000)⟩⟩, ⟨.polynomial 40, [25, 87, 4], ⟨13, true, (88147/200000)⟩⟩, ⟨.polynomial 41, [91, 88, 14], ⟨14, true, (17911/50000)⟩⟩, ⟨.polynomial 42, [92, 84, 10], ⟨49, true, (19039/50000)⟩⟩, ⟨.polynomial 43, [92, 22, 8], ⟨48, true, (353457/1000000)⟩⟩, ⟨.polynomial 44, [92, 91, 16], ⟨15, true, (67167/200000)⟩⟩, ⟨.polynomial 45, [93, 87, 12], ⟨59, true, (73059/200000)⟩⟩, ⟨.polynomial 46, [20, 25, 23], ⟨58, true, (194769/500000)⟩⟩]
def state5 : List Endpoint := [⟨58, true, (194769/500000)⟩, ⟨59, true, (73059/200000)⟩, ⟨15, true, (67167/200000)⟩, ⟨48, true, (353457/1000000)⟩, ⟨49, true, (19039/50000)⟩, ⟨14, true, (17911/50000)⟩, ⟨13, true, (88147/200000)⟩, ⟨34, true, (357309/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [45, 26, 61], ⟨17, false, (248397/500000)⟩⟩, ⟨.polynomial 48, [91, 90, 14], ⟨79, true, (303763/1000000)⟩⟩, ⟨.polynomial 49, [20, 82, 73], ⟨239, true, (279817/1000000)⟩⟩, ⟨.polynomial 50, [86, 83, 19], ⟨249, true, (13047/40000)⟩⟩, ⟨.polynomial 51, [86, 14, 68], ⟨256, true, (70219/250000)⟩⟩, ⟨.polynomial 52, [87, 85, 27], ⟨259, true, (284699/1000000)⟩⟩, ⟨.polynomial 53, [79, 77, 34], ⟨139, true, (9359/31250)⟩⟩, ⟨.polynomial 54, [71, 31, 67], ⟨568, true, (295957/1000000)⟩⟩]
def state6 : List Endpoint := [⟨568, true, (295957/1000000)⟩, ⟨139, true, (9359/31250)⟩, ⟨259, true, (284699/1000000)⟩, ⟨256, true, (70219/250000)⟩, ⟨249, true, (13047/40000)⟩, ⟨239, true, (279817/1000000)⟩, ⟨79, true, (303763/1000000)⟩, ⟨17, false, (248397/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [68, 21, 33], ⟨689, true, (326379/1000000)⟩⟩, ⟨.polynomial 56, [12, 68], ⟨248, true, (57527/500000)⟩⟩, ⟨.polynomial 57, [112, 9], ⟨27, true, (14351/100000)⟩⟩, ⟨.polynomial 58, [104, 68], ⟨127, true, (80399/500000)⟩⟩, ⟨.polynomial 59, [104, 69], ⟨128, true, (199989/500000)⟩⟩, ⟨.polynomial 60, [], ⟨159, false, (249/1000)⟩⟩, ⟨.polynomial 61, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [73, 97, 36, 4, 22, 102, 94], ⟨347, true, (134969/1000000)⟩⟩]
def state7 : List Endpoint := [⟨347, true, (134969/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨128, true, (199989/500000)⟩, ⟨127, true, (80399/500000)⟩, ⟨27, true, (14351/100000)⟩, ⟨248, true, (57527/500000)⟩, ⟨689, true, (326379/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [74, 98, 37, 5, 19, 6, 85], ⟨478, true, (5273/40000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [74, 98, 111, 118, 26, 35, 90], ⟨367, true, (108609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [75, 99, 112, 119, 116, 103, 88], ⟨456, true, (17797/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [76, 100, 113, 120, 24, 103], ⟨146, true, (90923/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [77, 101, 114, 121, 24, 16, 87], ⟨469, true, (102393/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [78, 102, 115, 122, 22, 15, 86], ⟨569, true, (192563/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,7, true⟩, [79, 103, 116, 123, 115, 10], ⟨167, true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [80, 104, 117, 124, 21, 103, 51], ⟨679, true, (142621/1000000)⟩⟩]
def state8 : List Endpoint := [⟨679, true, (142621/1000000)⟩, ⟨167, true, (94371/1000000)⟩, ⟨569, true, (192563/1000000)⟩, ⟨469, true, (102393/500000)⟩, ⟨146, true, (90923/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨367, true, (108609/1000000)⟩, ⟨478, true, (5273/40000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [79, 8, 120, 33, 26, 99, 94], ⟨157, true, (101979/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [78, 36, 119, 57, 27, 100], ⟨156, true, (512/3125)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [77, 97, 24, 35, 124, 105, 94], ⟨457, true, (11329/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [78, 98, 25, 36, 27, 58, 50], ⟨578, true, (131639/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [79, 99, 26, 37, 116, 57], ⟨789, true, (118539/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 5,6, false⟩, [79, 12, 55, 125, 124, 10, 21], ⟨567, true, (2012/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [78, 4, 124, 125, 126, 3, 47], ⟨467, true, (51957/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 1,9, false⟩, [79, 5, 125, 126, 16, 17], ⟨169, false, (106957/500000)⟩⟩]
def state9 : List Endpoint := [⟨169, false, (106957/500000)⟩, ⟨467, true, (51957/500000)⟩, ⟨567, true, (2012/15625)⟩, ⟨789, true, (118539/1000000)⟩, ⟨578, true, (131639/1000000)⟩, ⟨457, true, (11329/100000)⟩, ⟨156, true, (512/3125)⟩, ⟨157, true, (101979/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨169, false, (106957/500000)⟩, ⟨467, true, (51957/500000)⟩, ⟨567, true, (2012/15625)⟩, ⟨789, true, (118539/1000000)⟩, ⟨578, true, (131639/1000000)⟩, ⟨457, true, (11329/100000)⟩, ⟨157, true, (101979/500000)⟩, ⟨679, true, (142621/1000000)⟩, ⟨167, true, (94371/1000000)⟩, ⟨569, true, (192563/1000000)⟩, ⟨469, true, (102393/500000)⟩, ⟨146, true, (90923/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨367, true, (108609/1000000)⟩, ⟨478, true, (5273/40000)⟩, ⟨19, false, (249/1000)⟩, ⟨128, true, (199989/500000)⟩, ⟨127, true, (80399/500000)⟩, ⟨689, true, (326379/1000000)⟩, ⟨139, true, (9359/31250)⟩, ⟨256, true, (70219/250000)⟩, ⟨239, true, (279817/1000000)⟩, ⟨17, false, (248397/500000)⟩, ⟨59, true, (73059/200000)⟩, ⟨13, true, (88147/200000)⟩, ⟨29, true, (336211/1000000)⟩, ⟨136, true, (87653/500000)⟩, ⟨57, true, (58193/500000)⟩, ⟨589, true, (111357/1000000)⟩, ⟨78, true, (32639/200000)⟩, ⟨38, true, (61907/500000)⟩, ⟨358, true, (47757/500000)⟩, ⟨36, true, (172429/1000000)⟩, ⟨28, true, (68553/500000)⟩, ⟨367, false, (57353/250000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨139, false, (6629373901369/10040000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22562911/50200000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 23, 25, 27, 29, 31, 33, 38, 40, 43, 53, 55, 58, 59, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [46, 9, 86, 92, 53, 37], ⟨356, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [47, 10, 87, 93, 45, 29], ⟨689, false, (613787/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [24, 10, 89, 93, 91, 31], ⟨68, true, (160467/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [48, 65, 0, 94, 26, 66, 31], ⟨569, true, (196159/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,8, false⟩, [49, 64, 33, 94, 37, 20], ⟨278, true, (5181/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [49, 23, 91, 2, 104, 88, 26], ⟨236, true, (63601/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [48, 12, 23, 85, 90, 82, 81], ⟨347, true, (138341/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [49, 13, 24, 86, 90, 38, 76], ⟨378, true, (11409/100000)⟩⟩]
def state10 : List Endpoint := [⟨378, true, (11409/100000)⟩, ⟨347, true, (138341/1000000)⟩, ⟨236, true, (63601/500000)⟩, ⟨278, true, (5181/50000)⟩, ⟨569, true, (196159/1000000)⟩, ⟨68, true, (160467/1000000)⟩, ⟨689, false, (613787/1000000)⟩, ⟨356, false, (735583/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 1,6, false⟩, [48, 11, 85, 3, 86, 70, 69], ⟨167, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,6, true⟩, [47, 15, 79, 80, 3, 29, 87], ⟨267, true, (120893/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [9, 12, 23, 81, 29, 73, 71], ⟨179, true, (64573/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [47, 0, 79, 81, 110, 109, 36], ⟨27, true, (38363/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [47, 71, 72, 3, 101, 9], ⟨78, true, (166553/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [11, 16, 20, 72, 45, 43, 109], ⟨37, true, (54899/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [12, 17, 21, 73, 8, 97, 35], ⟨237, true, (127911/1000000)⟩⟩, ⟨.polynomial 62, [38, 59], ⟨589, true, (117189/1000000)⟩⟩]
def state11 : List Endpoint := [⟨589, true, (117189/1000000)⟩, ⟨237, true, (127911/1000000)⟩, ⟨37, true, (54899/250000)⟩, ⟨78, true, (166553/1000000)⟩, ⟨27, true, (38363/250000)⟩, ⟨179, true, (64573/500000)⟩, ⟨267, true, (120893/1000000)⟩, ⟨167, true, (22547/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 0, [103, 29], ⟨39, true, (708459/1000000)⟩⟩, ⟨.polynomial 63, [5, 44, 96], ⟨25, true, (181419/500000)⟩⟩, ⟨.polynomial 63, [75, 6, 97], ⟨57, false, (110887/250000)⟩⟩, ⟨.polynomial 64, [5, 112, 12], ⟨34, true, (450937/1000000)⟩⟩, ⟨.polynomial 1, [70, 6, 88], ⟨79, false, (258333/500000)⟩⟩, ⟨.polynomial 65, [115, 112, 32], ⟨14, true, (183923/500000)⟩⟩, ⟨.polynomial 66, [115, 9, 36], ⟨48, true, (195689/500000)⟩⟩, ⟨.polynomial 67, [117, 109, 33], ⟨49, true, (195393/500000)⟩⟩]
def state12 : List Endpoint := [⟨49, true, (195393/500000)⟩, ⟨48, true, (195689/500000)⟩, ⟨14, true, (183923/500000)⟩, ⟨79, false, (258333/500000)⟩, ⟨34, true, (450937/1000000)⟩, ⟨57, false, (110887/250000)⟩, ⟨25, true, (181419/500000)⟩, ⟨39, true, (708459/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨49, true, (195393/500000)⟩, ⟨48, true, (195689/500000)⟩, ⟨14, true, (183923/500000)⟩, ⟨79, false, (258333/500000)⟩, ⟨34, true, (450937/1000000)⟩, ⟨57, false, (110887/250000)⟩, ⟨25, true, (181419/500000)⟩, ⟨39, true, (708459/1000000)⟩, ⟨589, true, (117189/1000000)⟩, ⟨237, true, (127911/1000000)⟩, ⟨37, true, (54899/250000)⟩, ⟨78, true, (166553/1000000)⟩, ⟨27, true, (38363/250000)⟩, ⟨179, true, (64573/500000)⟩, ⟨267, true, (120893/1000000)⟩, ⟨167, true, (22547/200000)⟩, ⟨378, true, (11409/100000)⟩, ⟨236, true, (63601/500000)⟩, ⟨569, true, (196159/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨467, true, (51957/500000)⟩, ⟨567, true, (2012/15625)⟩, ⟨578, true, (131639/1000000)⟩, ⟨457, true, (11329/100000)⟩, ⟨157, true, (101979/500000)⟩, ⟨679, true, (142621/1000000)⟩, ⟨456, true, (17797/125000)⟩, ⟨478, true, (5273/40000)⟩, ⟨19, false, (249/1000)⟩, ⟨127, true, (80399/500000)⟩, ⟨13, true, (88147/200000)⟩, ⟨29, true, (336211/1000000)⟩, ⟨136, true, (87653/500000)⟩, ⟨57, true, (58193/500000)⟩, ⟨38, true, (61907/500000)⟩, ⟨367, false, (57353/250000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (26908104513/55000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 24, 25, 26, 28, 29, 30, 31, 36, 38, 39, 41, 48, 49, 50, 51, 54, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 121, 122, 123] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [33, 11, 22], ⟨58, true, (207289/500000)⟩⟩, ⟨.polynomial 69, [86, 81, 19], ⟨59, true, (382159/1000000)⟩⟩, ⟨.polynomial 70, [86, 83, 17], ⟨17, true, (59747/200000)⟩⟩, ⟨.polynomial 71, [47, 14, 62], ⟨17, false, (123359/250000)⟩⟩, ⟨.polynomial 72, [85, 84, 29], ⟨79, true, (328621/1000000)⟩⟩, ⟨.polynomial 73, [14, 77, 71], ⟨239, true, (313911/1000000)⟩⟩, ⟨.polynomial 74, [81, 20, 26], ⟨246, true, (317807/1000000)⟩⟩, ⟨.polynomial 75, [81, 36, 31], ⟨125, true, (114439/250000)⟩⟩]
def state13 : List Endpoint := [⟨125, true, (114439/250000)⟩, ⟨246, true, (317807/1000000)⟩, ⟨239, true, (313911/1000000)⟩, ⟨79, true, (328621/1000000)⟩, ⟨17, false, (123359/250000)⟩, ⟨17, true, (59747/200000)⟩, ⟨59, true, (382159/1000000)⟩, ⟨58, true, (207289/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 76, [82, 22, 29], ⟨256, true, (342661/1000000)⟩⟩, ⟨.polynomial 77, [76, 25, 68], ⟨138, true, (30009/100000)⟩⟩, ⟨.polynomial 78, [77, 76, 23], ⟨139, true, (157573/500000)⟩⟩, ⟨.polynomial 79, [31, 38, 69], ⟨468, true, (328739/1000000)⟩⟩, ⟨.polynomial 80, [33, 34, 70], ⟨568, true, (353407/1000000)⟩⟩, ⟨.polynomial 81, [28, 72, 71], ⟨168, true, (59747/200000)⟩⟩, ⟨.polynomial 2, [105, 97, 104, 48, 65], ⟨28, true, (37533/250000)⟩⟩, ⟨.polynomial 82, [21, 95, 46, 100, 60], ⟨26, true, (98503/1000000)⟩⟩]
def state14 : List Endpoint := [⟨26, true, (98503/1000000)⟩, ⟨28, true, (37533/250000)⟩, ⟨168, true, (59747/200000)⟩, ⟨568, true, (353407/1000000)⟩, ⟨468, true, (328739/1000000)⟩, ⟨139, true, (157573/500000)⟩, ⟨138, true, (30009/100000)⟩, ⟨256, true, (342661/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 4, [105, 96, 23, 101, 61], ⟨36, true, (87233/500000)⟩⟩, ⟨.polynomial 5, [101, 28, 100, 98, 13], ⟨68, true, (10137/62500)⟩⟩, ⟨.polynomial 83, [109, 88, 22, 96, 68], ⟨234, true, (101701/1000000)⟩⟩, ⟨.polynomial 8, [90, 9, 89, 87, 57], ⟨358, true, (19697/200000)⟩⟩, ⟨.polynomial 10, [90, 9, 89, 10, 58], ⟨389, true, (30283/250000)⟩⟩, ⟨.polynomial 14, [6, 11, 104, 99, 61], ⟨38, true, (26401/200000)⟩⟩, ⟨.polynomial 15, [23, 30, 101, 86, 68], ⟨489, true, (31491/250000)⟩⟩, ⟨.polynomial 16, [106, 81, 5, 82, 59], ⟨78, true, (16689/100000)⟩⟩]
def state15 : List Endpoint := [⟨78, true, (16689/100000)⟩, ⟨489, true, (31491/250000)⟩, ⟨38, true, (26401/200000)⟩, ⟨389, true, (30283/250000)⟩, ⟨358, true, (19697/200000)⟩, ⟨234, true, (101701/1000000)⟩, ⟨68, true, (10137/62500)⟩, ⟨36, true, (87233/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 84, [106, 90, 19, 13, 73], ⟨179, true, (33829/250000)⟩⟩, ⟨.polynomial 85, [20, 4, 104, 91, 74], ⟨789, true, (125833/1000000)⟩⟩, ⟨.polynomial 19, [24, 3, 105, 89, 74], ⟨589, true, (67211/500000)⟩⟩, ⟨.polynomial 86, [104, 37, 50, 118, 101, 31, 79], ⟨247, true, (100121/1000000)⟩⟩, ⟨.polynomial 87, [92, 23, 1, 114, 91, 4, 33], ⟨489, true, (132079/1000000)⟩⟩, ⟨.polynomial 23, [105, 109, 102, 29, 22, 111, 83], ⟨146, true, (98493/500000)⟩⟩, ⟨.polynomial 88, [16, 28, 17, 112, 92, 110, 73], ⟨156, true, (99/500)⟩⟩, ⟨.polynomial 26, [33, 105, 28, 108, 117, 23, 87], ⟨147, true, (90419/500000)⟩⟩]
def state16 : List Endpoint := [⟨147, true, (90419/500000)⟩, ⟨156, true, (99/500)⟩, ⟨146, true, (98493/500000)⟩, ⟨489, true, (132079/1000000)⟩, ⟨247, true, (100121/1000000)⟩, ⟨589, true, (67211/500000)⟩, ⟨789, true, (125833/1000000)⟩, ⟨179, true, (33829/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 29, [21, 16, 114, 49, 39, 105, 83], ⟨269, true, (164789/1000000)⟩⟩, ⟨.polynomial 89, [121, 100, 56, 63, 119, 101, 71], ⟨57, true, (131659/1000000)⟩⟩, ⟨.polynomial 30, [119, 23, 114, 102, 32, 66, 85], ⟨569, true, (220553/1000000)⟩⟩, ⟨.polynomial 31, [116, 24, 30, 67, 115, 102, 86], ⟨679, true, (181/1250)⟩⟩, ⟨.polynomial 90, [35, 102, 9, 46, 34, 52, 79], ⟨357, true, (12741/100000)⟩⟩, ⟨.polynomial 34, [128, 97, 31, 121, 44, 110, 91], ⟨136, true, (7337/40000)⟩⟩, ⟨.polynomial 91, [129, 12, 32, 14, 69, 54, 87], ⟨278, true, (61771/500000)⟩⟩, ⟨.polynomial 92, [51, 5, 113], ⟨25, true, (378111/1000000)⟩⟩]
def state17 : List Endpoint := [⟨25, true, (378111/1000000)⟩, ⟨278, true, (61771/500000)⟩, ⟨136, true, (7337/40000)⟩, ⟨357, true, (12741/100000)⟩, ⟨679, true, (181/1250)⟩, ⟨569, true, (220553/1000000)⟩, ⟨57, true, (131659/1000000)⟩, ⟨269, true, (164789/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨25, true, (378111/1000000)⟩, ⟨278, true, (61771/500000)⟩, ⟨136, true, (7337/40000)⟩, ⟨357, true, (12741/100000)⟩, ⟨679, true, (181/1250)⟩, ⟨569, true, (220553/1000000)⟩, ⟨57, true, (131659/1000000)⟩, ⟨269, true, (164789/1000000)⟩, ⟨147, true, (90419/500000)⟩, ⟨156, true, (99/500)⟩, ⟨146, true, (98493/500000)⟩, ⟨489, true, (132079/1000000)⟩, ⟨247, true, (100121/1000000)⟩, ⟨589, true, (67211/500000)⟩, ⟨179, true, (33829/250000)⟩, ⟨78, true, (16689/100000)⟩, ⟨38, true, (26401/200000)⟩, ⟨358, true, (19697/200000)⟩, ⟨234, true, (101701/1000000)⟩, ⟨36, true, (87233/500000)⟩, ⟨26, true, (98503/1000000)⟩, ⟨168, true, (59747/200000)⟩, ⟨568, true, (353407/1000000)⟩, ⟨468, true, (328739/1000000)⟩, ⟨138, true, (30009/100000)⟩, ⟨256, true, (342661/1000000)⟩, ⟨239, true, (313911/1000000)⟩, ⟨17, true, (59747/200000)⟩, ⟨79, false, (258333/500000)⟩, ⟨34, true, (450937/1000000)⟩, ⟨39, true, (708459/1000000)⟩, ⟨237, true, (127911/1000000)⟩, ⟨37, true, (54899/250000)⟩, ⟨27, true, (38363/250000)⟩, ⟨167, true, (22547/200000)⟩, ⟨169, false, (106957/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨19, false, (249/1000)⟩, ⟨367, false, (57353/250000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 21, 23, 24, 26, 27, 28, 30, 31, 34, 37, 43, 44, 47, 49, 50, 52, 55, 59, 66, 68, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 93, [20, 85, 76], ⟨12, true, (284503/1000000)⟩⟩, ⟨.polynomial 38, [21, 82, 8], ⟨29, true, (89073/250000)⟩⟩, ⟨.polynomial 40, [21, 87, 4], ⟨13, true, (450891/1000000)⟩⟩, ⟨.polynomial 94, [22, 55, 84], ⟨369, false, (140449/250000)⟩⟩, ⟨.polynomial 41, [92, 89, 14], ⟨14, true, (191493/500000)⟩⟩, ⟨.polynomial 44, [91, 90, 14], ⟨15, true, (48/125)⟩⟩, ⟨.polynomial 45, [92, 87, 11], ⟨59, true, (406553/1000000)⟩⟩, ⟨.polynomial 48, [89, 88, 11], ⟨79, true, (827/2500)⟩⟩]
def state18 : List Endpoint := [⟨79, true, (827/2500)⟩, ⟨59, true, (406553/1000000)⟩, ⟨15, true, (48/125)⟩, ⟨14, true, (191493/500000)⟩, ⟨369, false, (140449/250000)⟩, ⟨13, true, (450891/1000000)⟩, ⟨29, true, (89073/250000)⟩, ⟨12, true, (284503/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 95, [10, 4, 43], ⟨139, false, (118457/200000)⟩⟩, ⟨.polynomial 53, [79, 78, 23], ⟨139, true, (80329/250000)⟩⟩, ⟨.polynomial 58, [37, 68], ⟨127, true, (43043/250000)⟩⟩, ⟨.polynomial 96, [4, 39], ⟨579, true, (201223/1000000)⟩⟩, ⟨.polynomial 97, [36, 51], ⟨368, true, (160131/1000000)⟩⟩, ⟨.polynomial 98, [37, 4], ⟨389, true, (126347/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,6, false⟩, [74, 26, 101, 47, 100, 39, 50], ⟨567, true, (13763/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [74, 92, 21, 48, 44, 33, 89], ⟨347, true, (153621/1000000)⟩⟩]
def state19 : List Endpoint := [⟨347, true, (153621/1000000)⟩, ⟨567, true, (13763/100000)⟩, ⟨389, true, (126347/1000000)⟩, ⟨368, true, (160131/1000000)⟩, ⟨579, true, (201223/1000000)⟩, ⟨127, true, (43043/250000)⟩, ⟨139, true, (80329/250000)⟩, ⟨139, false, (118457/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [74, 92, 101, 36, 48, 47, 86], ⟨367, true, (15957/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [75, 93, 102, 37, 9, 92, 31], ⟨679, true, (38411/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [74, 2, 105, 50, 12, 89, 86], ⟨157, true, (54429/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,3, true⟩, [71, 88, 11, 51, 71], ⟨37, false, (202731/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,1, false⟩, [72, 89, 12, 52, 74, 57], ⟨17, false, (23857/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [73, 90, 13, 53, 110, 95, 87], ⟨457, true, (22857/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 1,9, true⟩, [74, 91, 14, 54, 105, 12], ⟨179, true, (27721/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 8,9, false⟩, [75, 92, 15, 55, 103, 9], ⟨789, true, (128231/1000000)⟩⟩]
def state20 : List Endpoint := [⟨789, true, (128231/1000000)⟩, ⟨179, true, (27721/200000)⟩, ⟨457, true, (22857/200000)⟩, ⟨17, false, (23857/50000)⟩, ⟨37, false, (202731/500000)⟩, ⟨157, true, (54429/250000)⟩, ⟨679, true, (38411/250000)⟩, ⟨367, true, (15957/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [74, 33, 109, 110, 111, 2, 32], ⟨467, true, (13547/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [73, 30, 106, 111, 25, 23], ⟨26, true, (20697/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [74, 31, 107, 112, 72, 39], ⟨689, false, (610537/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [6, 61, 109, 112, 111, 42], ⟨68, true, (167797/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [75, 49, 0, 113, 21, 92, 41], ⟨569, true, (13907/62500)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [57, 11, 110, 111, 120, 60, 55], ⟨236, true, (17381/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [74, 11, 19, 107, 109, 47, 54], ⟨378, true, (117071/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 1,6, false⟩, [73, 7, 106, 32, 107, 52, 94], ⟨167, true, (114829/1000000)⟩⟩]
def state21 : List Endpoint := [⟨167, true, (114829/1000000)⟩, ⟨378, true, (117071/1000000)⟩, ⟨236, true, (17381/125000)⟩, ⟨569, true, (13907/62500)⟩, ⟨68, true, (167797/1000000)⟩, ⟨689, false, (610537/1000000)⟩, ⟨26, true, (20697/200000)⟩, ⟨467, true, (13547/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 2,6, true⟩, [72, 13, 102, 35, 2, 57, 108], ⟨267, true, (8183/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [24, 10, 102, 103, 124, 32, 31], ⟨27, true, (164411/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,5, false⟩, [30, 16, 103, 17, 89, 120, 27], ⟨57, false, (424459/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [31, 17, 104, 18, 108, 58, 46], ⟨478, true, (17613/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [32, 18, 105, 19, 53, 58, 49], ⟨578, true, (2977/20000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [76, 98, 99, 5, 121, 9], ⟨78, true, (83991/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [11, 14, 20, 99, 57, 54, 68], ⟨37, true, (228731/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [12, 15, 21, 100, 9, 118, 65], ⟨237, true, (136321/1000000)⟩⟩]
def state22 : List Endpoint := [⟨237, true, (136321/1000000)⟩, ⟨37, true, (228731/1000000)⟩, ⟨78, true, (83991/500000)⟩, ⟨578, true, (2977/20000)⟩, ⟨478, true, (17613/125000)⟩, ⟨57, false, (424459/1000000)⟩, ⟨27, true, (164411/1000000)⟩, ⟨267, true, (8183/62500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨237, true, (136321/1000000)⟩, ⟨37, true, (228731/1000000)⟩, ⟨78, true, (83991/500000)⟩, ⟨578, true, (2977/20000)⟩, ⟨478, true, (17613/125000)⟩, ⟨57, false, (424459/1000000)⟩, ⟨27, true, (164411/1000000)⟩, ⟨267, true, (8183/62500)⟩, ⟨167, true, (114829/1000000)⟩, ⟨378, true, (117071/1000000)⟩, ⟨236, true, (17381/125000)⟩, ⟨569, true, (13907/62500)⟩, ⟨689, false, (610537/1000000)⟩, ⟨26, true, (20697/200000)⟩, ⟨467, true, (13547/125000)⟩, ⟨789, true, (128231/1000000)⟩, ⟨179, true, (27721/200000)⟩, ⟨457, true, (22857/200000)⟩, ⟨17, false, (23857/50000)⟩, ⟨37, false, (202731/500000)⟩, ⟨157, true, (54429/250000)⟩, ⟨679, true, (38411/250000)⟩, ⟨367, true, (15957/125000)⟩, ⟨347, true, (153621/1000000)⟩, ⟨567, true, (13763/100000)⟩, ⟨389, true, (126347/1000000)⟩, ⟨368, true, (160131/1000000)⟩, ⟨579, true, (201223/1000000)⟩, ⟨127, true, (43043/250000)⟩, ⟨14, true, (191493/500000)⟩, ⟨369, false, (140449/250000)⟩, ⟨13, true, (450891/1000000)⟩, ⟨136, true, (7337/40000)⟩, ⟨57, true, (131659/1000000)⟩, ⟨269, true, (164789/1000000)⟩, ⟨589, true, (67211/500000)⟩, ⟨38, true, (26401/200000)⟩, ⟨169, false, (106957/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨19, false, (249/1000)⟩, ⟨367, false, (57353/250000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 35, 36, 37, 42, 46, 47, 53, 56, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 8,9, true⟩, [12, 15, 21, 59, 12], ⟨789, false, (363893/1000000)⟩⟩, ⟨.polynomial 0, [81, 23], ⟨39, true, (363753/500000)⟩⟩, ⟨.polynomial 63, [8, 35, 77], ⟨25, true, (38907/100000)⟩⟩, ⟨.polynomial 99, [16, 86, 77], ⟨12, true, (57897/200000)⟩⟩, ⟨.polynomial 100, [17, 83, 38], ⟨29, true, (180637/500000)⟩⟩, ⟨.polynomial 64, [6, 90, 28], ⟨34, true, (59419/125000)⟩⟩, ⟨.polynomial 1, [57, 7, 73], ⟨79, false, (507531/1000000)⟩⟩, ⟨.polynomial 66, [92, 9, 11], ⟨48, true, (200943/500000)⟩⟩]
def state23 : List Endpoint := [⟨48, true, (200943/500000)⟩, ⟨79, false, (507531/1000000)⟩, ⟨34, true, (59419/125000)⟩, ⟨29, true, (180637/500000)⟩, ⟨12, true, (57897/200000)⟩, ⟨25, true, (38907/100000)⟩, ⟨39, true, (363753/500000)⟩, ⟨789, false, (363893/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 69, [92, 87, 19], ⟨59, true, (6383/15625)⟩⟩, ⟨.polynomial 70, [92, 89, 17], ⟨17, true, (300829/1000000)⟩⟩, ⟨.polynomial 72, [90, 89, 31], ⟨79, true, (84911/250000)⟩⟩, ⟨.polynomial 73, [11, 84, 78], ⟨239, true, (322321/1000000)⟩⟩, ⟨.polynomial 75, [87, 40, 32], ⟨125, true, (60361/125000)⟩⟩, ⟨.polynomial 76, [88, 20, 37], ⟨256, true, (180779/500000)⟩⟩, ⟨.polynomial 77, [82, 23, 74], ⟨138, true, (303071/1000000)⟩⟩, ⟨.polynomial 78, [83, 82, 31], ⟨139, true, (64921/200000)⟩⟩]
def state24 : List Endpoint := [⟨139, true, (64921/200000)⟩, ⟨138, true, (303071/1000000)⟩, ⟨256, true, (180779/500000)⟩, ⟨125, true, (60361/125000)⟩, ⟨239, true, (322321/1000000)⟩, ⟨79, true, (84911/250000)⟩, ⟨17, true, (300829/1000000)⟩, ⟨59, true, (6383/15625)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 79, [30, 20, 75], ⟨468, true, (8557/25000)⟩⟩, ⟨.polynomial 80, [41, 20, 76], ⟨568, true, (9487/25000)⟩⟩, ⟨.polynomial 81, [26, 78, 77], ⟨168, true, (300829/1000000)⟩⟩, ⟨.polynomial 2, [107, 101, 15, 55, 72], ⟨28, true, (38923/250000)⟩⟩, ⟨.polynomial 82, [17, 99, 15, 104, 68], ⟨26, true, (105731/1000000)⟩⟩, ⟨.polynomial 4, [108, 100, 19, 105, 69], ⟨36, true, (3543/20000)⟩⟩, ⟨.polynomial 5, [105, 24, 104, 102, 40], ⟨68, true, (16801/100000)⟩⟩, ⟨.polynomial 83, [111, 94, 17, 100, 75], ⟨234, true, (53133/500000)⟩⟩]
def state25 : List Endpoint := [⟨234, true, (53133/500000)⟩, ⟨68, true, (16801/100000)⟩, ⟨36, true, (3543/20000)⟩, ⟨26, true, (105731/1000000)⟩, ⟨28, true, (38923/250000)⟩, ⟨168, true, (300829/1000000)⟩, ⟨568, true, (9487/25000)⟩, ⟨468, true, (8557/25000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 8, [96, 9, 95, 93, 67], ⟨358, true, (19781/200000)⟩⟩, ⟨.polynomial 13, [15, 92, 14, 93, 44], ⟨179, true, (146903/1000000)⟩⟩, ⟨.polynomial 101, [28, 93, 15, 35, 45], ⟨789, true, (34149/250000)⟩⟩, ⟨.polynomial 14, [7, 12, 109, 104, 72], ⟨38, true, (67287/500000)⟩⟩, ⟨.polynomial 15, [20, 63, 106, 93, 77], ⟨489, true, (135271/1000000)⟩⟩, ⟨.polynomial 16, [111, 88, 6, 89, 70], ⟨78, true, (21003/125000)⟩⟩, ⟨.polynomial 102, [28, 94, 21, 100, 80], ⟨359, true, (6423/31250)⟩⟩, ⟨.polynomial 19, [22, 2, 109, 95, 81], ⟨589, true, (71459/500000)⟩⟩]
def state26 : List Endpoint := [⟨589, true, (71459/500000)⟩, ⟨359, true, (6423/31250)⟩, ⟨78, true, (21003/125000)⟩, ⟨489, true, (135271/1000000)⟩, ⟨38, true, (67287/500000)⟩, ⟨789, true, (34149/250000)⟩, ⟨179, true, (146903/1000000)⟩, ⟨358, true, (19781/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 86, [108, 33, 49, 120, 107, 26, 86], ⟨247, true, (104491/1000000)⟩⟩, ⟨.polynomial 87, [98, 22, 1, 118, 97, 3, 38], ⟨489, true, (8909/62500)⟩⟩, ⟨.polynomial 88, [15, 25, 16, 115, 97, 113, 81], ⟨156, true, (8429/40000)⟩⟩, ⟨.polynomial 26, [64, 110, 25, 111, 120, 22, 93], ⟨147, true, (93377/500000)⟩⟩, ⟨.polynomial 29, [20, 15, 117, 46, 34, 110, 89], ⟨269, true, (174109/1000000)⟩⟩, ⟨.polynomial 89, [123, 105, 54, 68, 122, 106, 80], ⟨57, true, (33371/250000)⟩⟩, ⟨.polynomial 30, [122, 22, 117, 107, 29, 70, 91], ⟨569, true, (233911/1000000)⟩⟩, ⟨.polynomial 103, [119, 64, 98, 37, 16, 106, 69], ⟨78, true, (169159/1000000)⟩⟩]
def state27 : List Endpoint := [⟨78, true, (169159/1000000)⟩, ⟨569, true, (233911/1000000)⟩, ⟨57, true, (33371/250000)⟩, ⟨269, true, (174109/1000000)⟩, ⟨147, true, (93377/500000)⟩, ⟨156, true, (8429/40000)⟩, ⟨489, true, (8909/62500)⟩, ⟨247, true, (104491/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨78, true, (169159/1000000)⟩, ⟨569, true, (233911/1000000)⟩, ⟨57, true, (33371/250000)⟩, ⟨269, true, (174109/1000000)⟩, ⟨147, true, (93377/500000)⟩, ⟨156, true, (8429/40000)⟩, ⟨489, true, (8909/62500)⟩, ⟨247, true, (104491/1000000)⟩, ⟨589, true, (71459/500000)⟩, ⟨359, true, (6423/31250)⟩, ⟨38, true, (67287/500000)⟩, ⟨789, true, (34149/250000)⟩, ⟨179, true, (146903/1000000)⟩, ⟨358, true, (19781/200000)⟩, ⟨234, true, (53133/500000)⟩, ⟨36, true, (3543/20000)⟩, ⟨26, true, (105731/1000000)⟩, ⟨168, true, (300829/1000000)⟩, ⟨568, true, (9487/25000)⟩, ⟨468, true, (8557/25000)⟩, ⟨138, true, (303071/1000000)⟩, ⟨256, true, (180779/500000)⟩, ⟨239, true, (322321/1000000)⟩, ⟨79, true, (84911/250000)⟩, ⟨17, true, (300829/1000000)⟩, ⟨59, true, (6383/15625)⟩, ⟨79, false, (507531/1000000)⟩, ⟨34, true, (59419/125000)⟩, ⟨29, true, (180637/500000)⟩, ⟨39, true, (363753/500000)⟩, ⟨789, false, (363893/1000000)⟩, ⟨237, true, (136321/1000000)⟩, ⟨37, true, (228731/1000000)⟩, ⟨27, true, (164411/1000000)⟩, ⟨267, true, (8183/62500)⟩, ⟨167, true, (114829/1000000)⟩, ⟨378, true, (117071/1000000)⟩, ⟨689, false, (610537/1000000)⟩, ⟨467, true, (13547/125000)⟩, ⟨457, true, (22857/200000)⟩, ⟨367, true, (15957/125000)⟩, ⟨347, true, (153621/1000000)⟩, ⟨567, true, (13763/100000)⟩, ⟨368, true, (160131/1000000)⟩, ⟨579, true, (201223/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨19, false, (249/1000)⟩, ⟨367, false, (57353/250000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 25, 26, 28, 29, 30, 31, 33, 34, 35, 38, 39, 40, 41, 46, 47, 48, 49, 52, 54, 57, 62, 63, 64, 66, 67, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 104, [9, 92, 25, 41, 29, 39, 61], ⟨479, true, (37653/200000)⟩⟩, ⟨.polynomial 34, [95, 69, 23, 91, 30, 82, 64], ⟨136, true, (9397/50000)⟩⟩, ⟨.polynomial 105, [96, 14, 24, 26, 30, 77, 60], ⟨127, true, (86959/500000)⟩⟩, ⟨.polynomial 106, [17, 69, 81, 37, 87, 41, 51], ⟨248, true, (17511/125000)⟩⟩, ⟨.polynomial 107, [48, 47, 78, 22, 13, 70, 41], ⟨357, true, (141889/1000000)⟩⟩, ⟨.polynomial 91, [99, 16, 27, 5, 33, 41, 63], ⟨278, true, (132071/1000000)⟩⟩, ⟨.polynomial 108, [84, 86, 2, 80, 90, 5, 36], ⟨234, true, (21537/200000)⟩⟩, ⟨.polynomial 92, [40, 9, 89], ⟨25, true, (78179/200000)⟩⟩]
def state28 : List Endpoint := [⟨25, true, (78179/200000)⟩, ⟨234, true, (21537/200000)⟩, ⟨278, true, (132071/1000000)⟩, ⟨357, true, (141889/1000000)⟩, ⟨248, true, (17511/125000)⟩, ⟨127, true, (86959/500000)⟩, ⟨136, true, (9397/50000)⟩, ⟨479, true, (37653/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 93, [24, 98, 89], ⟨12, true, (291731/1000000)⟩⟩, ⟨.polynomial 38, [25, 95, 12], ⟨29, true, (9321/25000)⟩⟩, ⟨.polynomial 40, [25, 100, 8], ⟨13, true, (45809/100000)⟩⟩, ⟨.polynomial 94, [26, 69, 97], ⟨369, false, (69889/125000)⟩⟩, ⟨.polynomial 109, [70, 35, 86], ⟨37, false, (198309/500000)⟩⟩, ⟨.polynomial 44, [104, 103, 18], ⟨15, true, (15869/40000)⟩⟩, ⟨.polynomial 45, [105, 100, 15], ⟨59, true, (419911/1000000)⟩⟩, ⟨.polynomial 110, [10, 55, 57], ⟨356, true, (16287/40000)⟩⟩]
def state29 : List Endpoint := [⟨356, true, (16287/40000)⟩, ⟨59, true, (419911/1000000)⟩, ⟨15, true, (15869/40000)⟩, ⟨37, false, (198309/500000)⟩, ⟨369, false, (69889/125000)⟩, ⟨13, true, (45809/100000)⟩, ⟨29, true, (9321/25000)⟩, ⟨12, true, (291731/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 95, [14, 4, 61], ⟨139, false, (292543/500000)⟩⟩, ⟨.polynomial 53, [92, 91, 29], ⟨139, true, (332903/1000000)⟩⟩, ⟨.polynomial 96, [3, 44], ⟨579, true, (3306/15625)⟩⟩, ⟨.polynomial 97, [39, 68], ⟨368, true, (80861/500000)⟩⟩, ⟨.polynomial 98, [40, 3], ⟨389, true, (25947/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [86, 103, 23, 54, 48, 14, 100], ⟨347, true, (161009/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [86, 103, 112, 38, 54, 53, 97], ⟨367, true, (6571/50000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [87, 104, 113, 39, 46, 103, 35], ⟨679, true, (79537/500000)⟩⟩]
def state30 : List Endpoint := [⟨679, true, (79537/500000)⟩, ⟨367, true, (6571/50000)⟩, ⟨347, true, (161009/1000000)⟩, ⟨389, true, (25947/200000)⟩, ⟨368, true, (80861/500000)⟩, ⟨579, true, (3306/15625)⟩, ⟨139, true, (332903/1000000)⟩, ⟨139, false, (292543/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [86, 2, 116, 56, 10, 100, 97], ⟨157, true, (3477/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [87, 3, 117, 57, 116, 9, 71], ⟨567, true, (142063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,1, false⟩, [84, 100, 49, 58, 86, 73], ⟨17, false, (118153/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [85, 101, 50, 59, 120, 106, 98], ⟨457, true, (11461/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [84, 29, 114, 119, 20, 18], ⟨26, true, (53809/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [85, 30, 115, 120, 121, 1, 28], ⟨467, true, (109469/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [86, 31, 116, 121, 85, 38], ⟨689, false, (30467/50000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [4, 66, 118, 121, 120, 31], ⟨68, true, (169851/1000000)⟩⟩]
def state31 : List Endpoint := [⟨68, true, (169851/1000000)⟩, ⟨689, false, (30467/50000)⟩, ⟨467, true, (109469/1000000)⟩, ⟨26, true, (53809/500000)⟩, ⟨457, true, (11461/100000)⟩, ⟨17, false, (118153/250000)⟩, ⟨567, true, (142063/1000000)⟩, ⟨157, true, (3477/15625)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [58, 8, 118, 119, 126, 63, 54], ⟨236, true, (71479/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [87, 37, 30, 40, 117, 111, 53], ⟨378, true, (118043/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 1,6, false⟩, [86, 45, 114, 28, 115, 51, 102], ⟨167, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,6, true⟩, [85, 10, 110, 30, 2, 56, 116], ⟨267, true, (67089/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [19, 48, 110, 111, 130, 27, 26], ⟨27, true, (169069/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,5, false⟩, [25, 13, 111, 14, 98, 128, 22], ⟨57, false, (25657/62500)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [26, 14, 112, 15, 116, 57, 44], ⟨478, true, (146109/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [27, 15, 113, 16, 52, 57, 47], ⟨578, true, (155919/1000000)⟩⟩]
def state32 : List Endpoint := [⟨578, true, (155919/1000000)⟩, ⟨478, true, (146109/1000000)⟩, ⟨57, false, (25657/62500)⟩, ⟨27, true, (169069/1000000)⟩, ⟨267, true, (67089/500000)⟩, ⟨167, true, (115051/1000000)⟩, ⟨378, true, (118043/1000000)⟩, ⟨236, true, (71479/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨578, true, (155919/1000000)⟩, ⟨478, true, (146109/1000000)⟩, ⟨57, false, (25657/62500)⟩, ⟨27, true, (169069/1000000)⟩, ⟨267, true, (67089/500000)⟩, ⟨167, true, (115051/1000000)⟩, ⟨378, true, (118043/1000000)⟩, ⟨236, true, (71479/500000)⟩, ⟨68, true, (169851/1000000)⟩, ⟨689, false, (30467/50000)⟩, ⟨467, true, (109469/1000000)⟩, ⟨26, true, (53809/500000)⟩, ⟨457, true, (11461/100000)⟩, ⟨567, true, (142063/1000000)⟩, ⟨679, true, (79537/500000)⟩, ⟨367, true, (6571/50000)⟩, ⟨347, true, (161009/1000000)⟩, ⟨389, true, (25947/200000)⟩, ⟨368, true, (80861/500000)⟩, ⟨579, true, (3306/15625)⟩, ⟨139, true, (332903/1000000)⟩, ⟨59, true, (419911/1000000)⟩, ⟨15, true, (15869/40000)⟩, ⟨37, false, (198309/500000)⟩, ⟨369, false, (69889/125000)⟩, ⟨13, true, (45809/100000)⟩, ⟨136, true, (9397/50000)⟩, ⟨78, true, (169159/1000000)⟩, ⟨57, true, (33371/250000)⟩, ⟨269, true, (174109/1000000)⟩, ⟨489, true, (8909/62500)⟩, ⟨38, true, (67287/500000)⟩, ⟨789, true, (34149/250000)⟩, ⟨36, true, (3543/20000)⟩, ⟨239, true, (322321/1000000)⟩, ⟨39, true, (363753/500000)⟩, ⟨169, false, (106957/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨19, false, (249/1000)⟩, ⟨367, false, (57353/250000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨38, false, (62423403/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 38, 40, 42, 43, 46, 50, 51, 55, 62, 69, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [9, 32, 14, 57, 33, 31, 35], ⟨37, true, (117307/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [10, 33, 15, 58, 8, 76, 35], ⟨237, true, (139199/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 8,9, true⟩, [11, 34, 16, 59, 11], ⟨789, false, (178633/500000)⟩⟩, ⟨.polynomial 0, [81, 18], ⟨39, true, (73127/100000)⟩⟩, ⟨.polynomial 63, [7, 32, 77], ⟨25, true, (395553/1000000)⟩⟩, ⟨.polynomial 99, [16, 86, 77], ⟨12, true, (146809/500000)⟩⟩, ⟨.polynomial 100, [17, 83, 35], ⟨29, true, (374727/1000000)⟩⟩, ⟨.polynomial 64, [6, 90, 23], ⟨34, true, (488623/1000000)⟩⟩]
def state33 : List Endpoint := [⟨34, true, (488623/1000000)⟩, ⟨29, true, (374727/1000000)⟩, ⟨12, true, (146809/500000)⟩, ⟨25, true, (395553/1000000)⟩, ⟨39, true, (73127/100000)⟩, ⟨789, false, (178633/500000)⟩, ⟨237, true, (139199/1000000)⟩, ⟨37, true, (117307/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 1, [57, 7, 73], ⟨79, false, (31353/62500)⟩⟩, ⟨.polynomial 70, [90, 87, 14], ⟨17, true, (301051/1000000)⟩⟩, ⟨.polynomial 72, [88, 87, 24], ⟨79, true, (172537/500000)⟩⟩, ⟨.polynomial 73, [9, 82, 76], ⟨239, true, (325199/1000000)⟩⟩, ⟨.polynomial 76, [85, 16, 25], ⟨256, true, (369241/1000000)⟩⟩, ⟨.polynomial 77, [79, 19, 71], ⟨138, true, (304043/1000000)⟩⟩, ⟨.polynomial 79, [24, 15, 71], ⟨468, true, (174289/500000)⟩⟩, ⟨.polynomial 80, [28, 15, 72], ⟨568, true, (195491/500000)⟩⟩]
def state34 : List Endpoint := [⟨568, true, (195491/500000)⟩, ⟨468, true, (174289/500000)⟩, ⟨138, true, (304043/1000000)⟩, ⟨256, true, (369241/1000000)⟩, ⟨239, true, (325199/1000000)⟩, ⟨79, true, (172537/500000)⟩, ⟨17, true, (301051/1000000)⟩, ⟨79, false, (31353/62500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 81, [21, 74, 73], ⟨168, true, (301051/1000000)⟩⟩, ⟨.polynomial 2, [102, 97, 11, 48, 68], ⟨28, true, (78831/500000)⟩⟩, ⟨.polynomial 82, [13, 95, 11, 100, 65], ⟨26, true, (108541/1000000)⟩⟩, ⟨.polynomial 111, [18, 96, 15, 97, 10], ⟨36, true, (22383/125000)⟩⟩, ⟨.polynomial 83, [105, 89, 12, 95, 70], ⟨234, true, (108747/1000000)⟩⟩, ⟨.polynomial 8, [91, 7, 90, 88, 63], ⟨358, true, (49521/500000)⟩⟩, ⟨.polynomial 13, [12, 87, 11, 88, 45], ⟨179, true, (30301/200000)⟩⟩, ⟨.polynomial 101, [50, 88, 12, 29, 46], ⟨789, true, (142367/1000000)⟩⟩]
def state35 : List Endpoint := [⟨789, true, (142367/1000000)⟩, ⟨179, true, (30301/200000)⟩, ⟨358, true, (49521/500000)⟩, ⟨234, true, (108747/1000000)⟩, ⟨36, true, (22383/125000)⟩, ⟨26, true, (108541/1000000)⟩, ⟨28, true, (78831/500000)⟩, ⟨168, true, (301051/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 14, [6, 10, 104, 99, 68], ⟨38, true, (135477/1000000)⟩⟩, ⟨.polynomial 102, [21, 87, 46, 93, 73], ⟨359, true, (209437/1000000)⟩⟩, ⟨.polynomial 19, [47, 56, 102, 88, 74], ⟨589, true, (148401/1000000)⟩⟩, ⟨.polynomial 86, [101, 26, 39, 112, 100, 19, 79], ⟨247, true, (26753/250000)⟩⟩, ⟨.polynomial 87, [91, 17, 1, 111, 90, 55, 30], ⟨489, true, (150117/1000000)⟩⟩, ⟨.polynomial 88, [12, 50, 13, 108, 90, 106, 75], ⟨156, true, (53991/250000)⟩⟩, ⟨.polynomial 29, [50, 11, 109, 37, 26, 102, 81], ⟨269, true, (177937/1000000)⟩⟩, ⟨.polynomial 89, [115, 97, 43, 56, 114, 98, 73], ⟨57, true, (2103/15625)⟩⟩]
def state36 : List Endpoint := [⟨57, true, (2103/15625)⟩, ⟨269, true, (177937/1000000)⟩, ⟨156, true, (53991/250000)⟩, ⟨489, true, (150117/1000000)⟩, ⟨247, true, (26753/250000)⟩, ⟨589, true, (148401/1000000)⟩, ⟨359, true, (209437/1000000)⟩, ⟨38, true, (135477/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 30, [114, 52, 109, 99, 53, 58, 83], ⟨569, true, (241121/1000000)⟩⟩, ⟨.polynomial 103, [111, 50, 90, 29, 41, 98, 57], ⟨78, true, (171467/1000000)⟩⟩, ⟨.polynomial 112, [101, 117, 56, 50, 59, 46, 86], ⟨147, true, (188977/1000000)⟩⟩, ⟨.polynomial 104, [9, 118, 56, 51, 31, 47, 87], ⟨479, true, (194979/1000000)⟩⟩, ⟨.polynomial 34, [121, 95, 24, 117, 32, 108, 90], ⟨136, true, (23629/125000)⟩⟩, ⟨.polynomial 105, [122, 14, 25, 27, 30, 103, 86], ⟨127, true, (88537/500000)⟩⟩, ⟨.polynomial 106, [17, 95, 107, 42, 113, 48, 77], ⟨248, true, (71427/500000)⟩⟩, ⟨.polynomial 37, [62, 48, 104, 47, 35, 96, 28], ⟨368, false, (457499/1000000)⟩⟩]
def state37 : List Endpoint := [⟨368, false, (457499/1000000)⟩, ⟨248, true, (71427/500000)⟩, ⟨127, true, (88537/500000)⟩, ⟨136, true, (23629/125000)⟩, ⟨479, true, (194979/1000000)⟩, ⟨147, true, (188977/1000000)⟩, ⟨78, true, (171467/1000000)⟩, ⟨569, true, (241121/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨368, false, (457499/1000000)⟩, ⟨248, true, (71427/500000)⟩, ⟨127, true, (88537/500000)⟩, ⟨136, true, (23629/125000)⟩, ⟨479, true, (194979/1000000)⟩, ⟨147, true, (188977/1000000)⟩, ⟨78, true, (171467/1000000)⟩, ⟨569, true, (241121/1000000)⟩, ⟨57, true, (2103/15625)⟩, ⟨269, true, (177937/1000000)⟩, ⟨156, true, (53991/250000)⟩, ⟨489, true, (150117/1000000)⟩, ⟨247, true, (26753/250000)⟩, ⟨589, true, (148401/1000000)⟩, ⟨359, true, (209437/1000000)⟩, ⟨38, true, (135477/1000000)⟩, ⟨789, true, (142367/1000000)⟩, ⟨179, true, (30301/200000)⟩, ⟨358, true, (49521/500000)⟩, ⟨36, true, (22383/125000)⟩, ⟨26, true, (108541/1000000)⟩, ⟨168, true, (301051/1000000)⟩, ⟨568, true, (195491/500000)⟩, ⟨468, true, (174289/500000)⟩, ⟨138, true, (304043/1000000)⟩, ⟨256, true, (369241/1000000)⟩, ⟨239, true, (325199/1000000)⟩, ⟨79, true, (172537/500000)⟩, ⟨79, false, (31353/62500)⟩, ⟨34, true, (488623/1000000)⟩, ⟨29, true, (374727/1000000)⟩, ⟨39, true, (73127/100000)⟩, ⟨789, false, (178633/500000)⟩, ⟨237, true, (139199/1000000)⟩, ⟨37, true, (117307/500000)⟩, ⟨27, true, (169069/1000000)⟩, ⟨167, true, (115051/1000000)⟩, ⟨378, true, (118043/1000000)⟩, ⟨689, false, (30467/50000)⟩, ⟨567, true, (142063/1000000)⟩, ⟨367, true, (6571/50000)⟩, ⟨368, true, (80861/500000)⟩, ⟨579, true, (3306/15625)⟩, ⟨169, false, (106957/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨19, false, (249/1000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 36, 37, 38, 39, 43, 45, 46, 49, 53, 55, 58, 59, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 107, [42, 41, 70, 22, 14, 62, 38], ⟨357, true, (147793/1000000)⟩⟩, ⟨.polynomial 91, [91, 17, 27, 7, 31, 38, 56], ⟨278, true, (136549/1000000)⟩⟩, ⟨.polynomial 108, [76, 78, 3, 72, 82, 6, 34], ⟨234, true, (2243/20000)⟩⟩, ⟨.polynomial 92, [38, 11, 81], ⟨25, true, (396661/1000000)⟩⟩, ⟨.polynomial 93, [24, 90, 81], ⟨12, true, (294541/1000000)⟩⟩, ⟨.polynomial 38, [25, 87, 14], ⟨29, true, (189739/500000)⟩⟩, ⟨.polynomial 40, [25, 92, 9], ⟨13, true, (57637/125000)⟩⟩, ⟨.polynomial 94, [26, 62, 89], ⟨369, false, (278599/500000)⟩⟩]
def state38 : List Endpoint := [⟨369, false, (278599/500000)⟩, ⟨13, true, (57637/125000)⟩, ⟨29, true, (189739/500000)⟩, ⟨12, true, (294541/1000000)⟩, ⟨25, true, (396661/1000000)⟩, ⟨234, true, (2243/20000)⟩, ⟨278, true, (136549/1000000)⟩, ⟨357, true, (147793/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 109, [63, 35, 78], ⟨37, false, (97797/250000)⟩⟩, ⟨.polynomial 44, [96, 95, 19], ⟨15, true, (100491/250000)⟩⟩, ⟨.polynomial 45, [97, 92, 17], ⟨59, true, (427121/1000000)⟩⟩, ⟨.polynomial 110, [10, 51, 50], ⟨356, true, (105319/250000)⟩⟩, ⟨.polynomial 95, [15, 4, 55], ⟨139, false, (1819/3125)⟩⟩, ⟨.polynomial 53, [84, 83, 30], ⟨139, true, (67501/200000)⟩⟩, ⟨.polynomial 96, [3, 42], ⟨579, true, (217673/1000000)⟩⟩, ⟨.polynomial 97, [39, 61], ⟨368, true, (507/3125)⟩⟩]
def state39 : List Endpoint := [⟨368, true, (507/3125)⟩, ⟨579, true, (217673/1000000)⟩, ⟨139, true, (67501/200000)⟩, ⟨139, false, (1819/3125)⟩, ⟨356, true, (105319/250000)⟩, ⟨59, true, (427121/1000000)⟩, ⟨15, true, (100491/250000)⟩, ⟨37, false, (97797/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 98, [40, 3], ⟨389, true, (32761/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [78, 95, 25, 52, 46, 14, 92], ⟨347, true, (82837/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [78, 95, 104, 38, 52, 51, 89], ⟨367, true, (1333/10000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [79, 96, 105, 39, 46, 95, 36], ⟨679, true, (161741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [78, 2, 108, 54, 10, 92, 89], ⟨157, true, (112561/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [79, 3, 109, 55, 108, 9, 65], ⟨567, true, (144003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,1, false⟩, [77, 92, 49, 56, 78, 67], ⟨17, false, (469697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [78, 93, 50, 57, 112, 98, 90], ⟨457, true, (11481/100000)⟩⟩]
def state40 : List Endpoint := [⟨457, true, (11481/100000)⟩, ⟨17, false, (469697/1000000)⟩, ⟨567, true, (144003/1000000)⟩, ⟨157, true, (112561/500000)⟩, ⟨679, true, (161741/1000000)⟩, ⟨367, true, (1333/10000)⟩, ⟨347, true, (82837/500000)⟩, ⟨389, true, (32761/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [77, 31, 106, 111, 20, 18], ⟨26, true, (54683/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [78, 32, 107, 112, 113, 1, 29], ⟨467, true, (110443/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [79, 33, 108, 113, 78, 39], ⟨689, false, (608567/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [4, 63, 110, 113, 112, 33], ⟨68, true, (85681/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [56, 8, 110, 111, 118, 61, 54], ⟨236, true, (144611/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,7, true⟩, [57, 9, 111, 112, 20, 99], ⟨367, false, (228903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [81, 35, 32, 42, 110, 104, 54], ⟨378, true, (59383/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 1,6, false⟩, [80, 47, 107, 29, 108, 52, 95], ⟨167, true, (4603/40000)⟩⟩]
def state41 : List Endpoint := [⟨167, true, (4603/40000)⟩, ⟨378, true, (59383/500000)⟩, ⟨367, false, (228903/1000000)⟩, ⟨236, true, (144611/1000000)⟩, ⟨68, true, (85681/500000)⟩, ⟨689, false, (608567/1000000)⟩, ⟨467, true, (110443/1000000)⟩, ⟨26, true, (54683/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 2,6, true⟩, [79, 11, 103, 31, 3, 57, 109], ⟨267, true, (67783/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [20, 50, 103, 104, 123, 28, 27], ⟨27, true, (170971/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,5, false⟩, [26, 14, 104, 15, 91, 121, 23], ⟨57, false, (100703/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [27, 15, 105, 16, 109, 58, 46], ⟨478, true, (149321/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [28, 16, 106, 17, 54, 58, 49], ⟨578, true, (19947/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [10, 53, 17, 99, 56, 52, 68], ⟨37, true, (236721/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [11, 54, 18, 100, 9, 118, 64], ⟨237, true, (140557/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 8,9, true⟩, [12, 55, 19, 101, 12], ⟨789, false, (176913/500000)⟩⟩]
def state42 : List Endpoint := [⟨789, false, (176913/500000)⟩, ⟨237, true, (140557/1000000)⟩, ⟨37, true, (236721/1000000)⟩, ⟨578, true, (19947/125000)⟩, ⟨478, true, (149321/1000000)⟩, ⟨57, false, (100703/250000)⟩, ⟨27, true, (170971/1000000)⟩, ⟨267, true, (67783/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨789, false, (176913/500000)⟩, ⟨237, true, (140557/1000000)⟩, ⟨37, true, (236721/1000000)⟩, ⟨578, true, (19947/125000)⟩, ⟨478, true, (149321/1000000)⟩, ⟨57, false, (100703/250000)⟩, ⟨27, true, (170971/1000000)⟩, ⟨267, true, (67783/500000)⟩, ⟨167, true, (4603/40000)⟩, ⟨378, true, (59383/500000)⟩, ⟨367, false, (228903/1000000)⟩, ⟨236, true, (144611/1000000)⟩, ⟨68, true, (85681/500000)⟩, ⟨689, false, (608567/1000000)⟩, ⟨467, true, (110443/1000000)⟩, ⟨26, true, (54683/500000)⟩, ⟨457, true, (11481/100000)⟩, ⟨567, true, (144003/1000000)⟩, ⟨679, true, (161741/1000000)⟩, ⟨367, true, (1333/10000)⟩, ⟨347, true, (82837/500000)⟩, ⟨389, true, (32761/250000)⟩, ⟨368, true, (507/3125)⟩, ⟨579, true, (217673/1000000)⟩, ⟨139, true, (67501/200000)⟩, ⟨59, true, (427121/1000000)⟩, ⟨15, true, (100491/250000)⟩, ⟨37, false, (97797/250000)⟩, ⟨369, false, (278599/500000)⟩, ⟨13, true, (57637/125000)⟩, ⟨368, false, (457499/1000000)⟩, ⟨136, true, (23629/125000)⟩, ⟨78, true, (171467/1000000)⟩, ⟨57, true, (2103/15625)⟩, ⟨269, true, (177937/1000000)⟩, ⟨489, true, (150117/1000000)⟩, ⟨38, true, (135477/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨19, false, (249/1000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 40, 43, 46, 48, 49, 51, 55, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 0, [77, 19], ⟨39, true, (14663/20000)⟩⟩, ⟨.polynomial 63, [7, 34, 73], ⟨25, true, (398563/1000000)⟩⟩, ⟨.polynomial 99, [17, 82, 73], ⟨12, true, (147683/500000)⟩⟩, ⟨.polynomial 100, [18, 79, 37], ⟨29, true, (380303/1000000)⟩⟩, ⟨.polynomial 64, [6, 86, 24], ⟨34, true, (99079/200000)⟩⟩, ⟨.polynomial 1, [54, 7, 69], ⟨79, false, (499541/1000000)⟩⟩, ⟨.polynomial 70, [86, 83, 14], ⟨17, true, (12043/40000)⟩⟩, ⟨.polynomial 72, [84, 83, 25], ⟨79, true, (347741/1000000)⟩⟩]
def state43 : List Endpoint := [⟨79, true, (347741/1000000)⟩, ⟨17, true, (12043/40000)⟩, ⟨79, false, (499541/1000000)⟩, ⟨34, true, (99079/200000)⟩, ⟨29, true, (380303/1000000)⟩, ⟨12, true, (147683/500000)⟩, ⟨25, true, (398563/1000000)⟩, ⟨39, true, (14663/20000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 73, [9, 78, 72], ⟨239, true, (326557/1000000)⟩⟩, ⟨.polynomial 76, [81, 16, 26], ⟨256, true, (372569/1000000)⟩⟩, ⟨.polynomial 113, [30, 29, 24], ⟨346, true, (409417/1000000)⟩⟩, ⟨.polynomial 77, [76, 20, 68], ⟨138, true, (152383/500000)⟩⟩, ⟨.polynomial 79, [26, 16, 68], ⟨468, true, (88191/250000)⟩⟩, ⟨.polynomial 80, [30, 16, 69], ⟨568, true, (396579/1000000)⟩⟩, ⟨.polynomial 81, [22, 71, 70], ⟨168, true, (12043/40000)⟩⟩, ⟨.polynomial 2, [99, 94, 12, 51, 65], ⟨28, true, (79211/500000)⟩⟩]
def state44 : List Endpoint := [⟨28, true, (79211/500000)⟩, ⟨168, true, (12043/40000)⟩, ⟨568, true, (396579/1000000)⟩, ⟨468, true, (88191/250000)⟩, ⟨138, true, (152383/500000)⟩, ⟨346, true, (409417/1000000)⟩, ⟨256, true, (372569/1000000)⟩, ⟨239, true, (326557/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 82, [14, 92, 12, 97, 63], ⟨26, true, (109751/1000000)⟩⟩, ⟨.polynomial 111, [19, 93, 16, 94, 11], ⟨36, true, (180561/1000000)⟩⟩, ⟨.polynomial 114, [29, 86, 92, 7, 48], ⟨234, true, (56311/500000)⟩⟩, ⟨.polynomial 8, [88, 7, 87, 85, 61], ⟨358, true, (12393/125000)⟩⟩, ⟨.polynomial 13, [13, 84, 12, 85, 47], ⟨179, true, (154247/1000000)⟩⟩, ⟨.polynomial 101, [53, 85, 13, 30, 48], ⟨789, true, (146339/1000000)⟩⟩, ⟨.polynomial 14, [6, 10, 101, 96, 66], ⟨38, true, (67947/500000)⟩⟩, ⟨.polynomial 102, [22, 84, 48, 90, 71], ⟨359, true, (211849/1000000)⟩⟩]
def state45 : List Endpoint := [⟨359, true, (211849/1000000)⟩, ⟨38, true, (67947/500000)⟩, ⟨789, true, (146339/1000000)⟩, ⟨179, true, (154247/1000000)⟩, ⟨358, true, (12393/125000)⟩, ⟨234, true, (56311/500000)⟩, ⟨36, true, (180561/1000000)⟩, ⟨26, true, (109751/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 19, [49, 59, 99, 85, 72], ⟨589, true, (76743/500000)⟩⟩, ⟨.polynomial 86, [98, 27, 41, 109, 97, 20, 76], ⟨247, true, (54069/500000)⟩⟩, ⟨.polynomial 87, [88, 18, 1, 108, 87, 58, 31], ⟨489, true, (155309/1000000)⟩⟩, ⟨.polynomial 88, [12, 52, 13, 105, 87, 103, 73], ⟨156, true, (109523/500000)⟩⟩, ⟨.polynomial 29, [52, 11, 106, 39, 27, 99, 78], ⟨269, true, (17981/100000)⟩⟩, ⟨.polynomial 89, [112, 94, 45, 58, 111, 95, 71], ⟨57, true, (13509/100000)⟩⟩, ⟨.polynomial 30, [111, 54, 106, 96, 55, 61, 80], ⟨569, true, (244529/1000000)⟩⟩, ⟨.polynomial 103, [108, 52, 87, 30, 43, 95, 59], ⟨78, true, (172841/1000000)⟩⟩]
def state46 : List Endpoint := [⟨78, true, (172841/1000000)⟩, ⟨569, true, (244529/1000000)⟩, ⟨57, true, (13509/100000)⟩, ⟨269, true, (17981/100000)⟩, ⟨156, true, (109523/500000)⟩, ⟨489, true, (155309/1000000)⟩, ⟨247, true, (54069/500000)⟩, ⟨589, true, (76743/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 112, [98, 114, 58, 52, 61, 48, 83], ⟨147, true, (192577/1000000)⟩⟩, ⟨.polynomial 104, [9, 115, 58, 53, 32, 49, 84], ⟨479, true, (39849/200000)⟩⟩, ⟨.polynomial 34, [118, 92, 25, 114, 33, 105, 87], ⟨136, true, (37913/200000)⟩⟩, ⟨.polynomial 105, [119, 14, 26, 28, 31, 100, 84], ⟨127, true, (178509/1000000)⟩⟩, ⟨.polynomial 106, [17, 92, 104, 43, 110, 50, 46], ⟨248, true, (72853/500000)⟩⟩, ⟨.polynomial 37, [64, 50, 101, 49, 36, 93, 29], ⟨368, false, (442699/1000000)⟩⟩, ⟨.polynomial 107, [61, 60, 102, 24, 14, 94, 51], ⟨357, true, (4719/31250)⟩⟩, ⟨.polynomial 91, [123, 17, 30, 7, 35, 48, 88], ⟨278, true, (138941/1000000)⟩⟩]
def state47 : List Endpoint := [⟨278, true, (138941/1000000)⟩, ⟨357, true, (4719/31250)⟩, ⟨368, false, (442699/1000000)⟩, ⟨248, true, (72853/500000)⟩, ⟨127, true, (178509/1000000)⟩, ⟨136, true, (37913/200000)⟩, ⟨479, true, (39849/200000)⟩, ⟨147, true, (192577/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨278, true, (138941/1000000)⟩, ⟨357, true, (4719/31250)⟩, ⟨368, false, (442699/1000000)⟩, ⟨248, true, (72853/500000)⟩, ⟨127, true, (178509/1000000)⟩, ⟨136, true, (37913/200000)⟩, ⟨479, true, (39849/200000)⟩, ⟨147, true, (192577/1000000)⟩, ⟨78, true, (172841/1000000)⟩, ⟨569, true, (244529/1000000)⟩, ⟨57, true, (13509/100000)⟩, ⟨269, true, (17981/100000)⟩, ⟨156, true, (109523/500000)⟩, ⟨489, true, (155309/1000000)⟩, ⟨247, true, (54069/500000)⟩, ⟨589, true, (76743/500000)⟩, ⟨38, true, (67947/500000)⟩, ⟨789, true, (146339/1000000)⟩, ⟨179, true, (154247/1000000)⟩, ⟨358, true, (12393/125000)⟩, ⟨36, true, (180561/1000000)⟩, ⟨26, true, (109751/1000000)⟩, ⟨168, true, (12043/40000)⟩, ⟨568, true, (396579/1000000)⟩, ⟨468, true, (88191/250000)⟩, ⟨138, true, (152383/500000)⟩, ⟨256, true, (372569/1000000)⟩, ⟨239, true, (326557/1000000)⟩, ⟨79, true, (347741/1000000)⟩, ⟨79, false, (499541/1000000)⟩, ⟨34, true, (99079/200000)⟩, ⟨39, true, (14663/20000)⟩, ⟨789, false, (176913/500000)⟩, ⟨237, true, (140557/1000000)⟩, ⟨37, true, (236721/1000000)⟩, ⟨27, true, (170971/1000000)⟩, ⟨167, true, (4603/40000)⟩, ⟨567, true, (144003/1000000)⟩, ⟨367, true, (1333/10000)⟩, ⟨169, false, (106957/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨19, false, (249/1000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 30, 31, 32, 34, 35, 39, 40, 41, 42, 46, 48, 57, 59, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 108, [70, 72, 3, 66, 76, 6, 32], ⟨234, true, (115111/1000000)⟩⟩, ⟨.polynomial 92, [36, 11, 75], ⟨25, true, (399061/1000000)⟩⟩, ⟨.polynomial 93, [23, 84, 75], ⟨12, true, (295751/1000000)⟩⟩, ⟨.polynomial 38, [24, 81, 14], ⟨29, true, (382561/1000000)⟩⟩, ⟨.polynomial 40, [24, 86, 9], ⟨13, true, (231563/500000)⟩⟩, ⟨.polynomial 94, [25, 56, 83], ⟨369, false, (555701/1000000)⟩⟩, ⟨.polynomial 109, [57, 34, 72], ⟨37, false, (388521/1000000)⟩⟩, ⟨.polynomial 44, [90, 89, 19], ⟨15, true, (202523/500000)⟩⟩]
def state48 : List Endpoint := [⟨15, true, (202523/500000)⟩, ⟨37, false, (388521/1000000)⟩, ⟨369, false, (555701/1000000)⟩, ⟨13, true, (231563/500000)⟩, ⟨29, true, (382561/1000000)⟩, ⟨12, true, (295751/1000000)⟩, ⟨25, true, (399061/1000000)⟩, ⟨234, true, (115111/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 45, [91, 86, 17], ⟨59, true, (430529/1000000)⟩⟩, ⟨.polynomial 110, [10, 47, 46], ⟨356, true, (428311/1000000)⟩⟩, ⟨.polynomial 95, [15, 4, 49], ⟨139, false, (11601/20000)⟩⟩, ⟨.polynomial 53, [78, 77, 29], ⟨139, true, (340247/1000000)⟩⟩, ⟨.polynomial 96, [3, 41], ⟨579, true, (220297/1000000)⟩⟩, ⟨.polynomial 97, [38, 55], ⟨368, true, (81313/500000)⟩⟩, ⟨.polynomial 98, [39, 3], ⟨389, true, (3299/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [72, 89, 25, 50, 45, 14, 86], ⟨347, true, (84223/500000)⟩⟩]
def state49 : List Endpoint := [⟨347, true, (84223/500000)⟩, ⟨389, true, (3299/25000)⟩, ⟨368, true, (81313/500000)⟩, ⟨579, true, (220297/1000000)⟩, ⟨139, true, (340247/1000000)⟩, ⟨139, false, (11601/20000)⟩, ⟨356, true, (428311/1000000)⟩, ⟨59, true, (430529/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [72, 89, 98, 37, 50, 49, 83], ⟨367, true, (33511/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [73, 90, 99, 38, 48, 44, 5], ⟨369, true, (41727/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [74, 91, 100, 39, 46, 90, 36], ⟨679, true, (163171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [73, 3, 103, 53, 11, 87, 84], ⟨157, true, (113343/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [74, 4, 104, 54, 103, 10, 60], ⟨567, true, (144921/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,3, true⟩, [72, 3, 99, 41, 72], ⟨36, false, (19937/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,1, false⟩, [73, 88, 50, 56, 74, 63], ⟨17, false, (117163/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [74, 89, 51, 57, 108, 94, 86], ⟨457, true, (28727/250000)⟩⟩]
def state50 : List Endpoint := [⟨457, true, (28727/250000)⟩, ⟨17, false, (117163/250000)⟩, ⟨36, false, (19937/62500)⟩, ⟨567, true, (144921/1000000)⟩, ⟨157, true, (113343/500000)⟩, ⟨679, true, (163171/1000000)⟩, ⟨369, true, (41727/100000)⟩, ⟨367, true, (33511/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [73, 33, 102, 107, 22, 20], ⟨26, true, (110139/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [74, 34, 103, 108, 109, 1, 31], ⟨467, true, (55529/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [75, 35, 104, 109, 74, 41], ⟨689, false, (607851/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [4, 63, 106, 109, 108, 35], ⟨68, true, (172017/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [57, 9, 106, 107, 114, 61, 55], ⟨236, true, (29067/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,7, true⟩, [58, 10, 107, 108, 22, 95], ⟨367, false, (45309/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [77, 37, 34, 44, 106, 100, 55], ⟨378, true, (59563/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 1,6, false⟩, [76, 48, 103, 31, 104, 53, 91], ⟨167, true, (115077/1000000)⟩⟩]
def state51 : List Endpoint := [⟨167, true, (115077/1000000)⟩, ⟨378, true, (59563/500000)⟩, ⟨367, false, (45309/200000)⟩, ⟨236, true, (29067/200000)⟩, ⟨68, true, (172017/1000000)⟩, ⟨689, false, (607851/1000000)⟩, ⟨467, true, (55529/500000)⟩, ⟨26, true, (110139/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 2,6, true⟩, [75, 12, 99, 33, 3, 58, 105], ⟨267, true, (68099/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [22, 51, 99, 100, 119, 30, 29], ⟨27, true, (42983/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,5, false⟩, [28, 15, 100, 17, 87, 117, 25], ⟨57, false, (398969/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [29, 16, 101, 18, 105, 59, 48], ⟨478, true, (151503/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [30, 17, 102, 19, 55, 59, 51], ⟨578, true, (162029/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [10, 54, 18, 95, 57, 53, 68], ⟨37, true, (119013/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [11, 55, 19, 96, 9, 114, 65], ⟨237, true, (141333/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 8,9, true⟩, [12, 56, 20, 97, 12], ⟨789, false, (1099/3125)⟩⟩]
def state52 : List Endpoint := [⟨789, false, (1099/3125)⟩, ⟨237, true, (141333/1000000)⟩, ⟨37, true, (119013/500000)⟩, ⟨578, true, (162029/1000000)⟩, ⟨478, true, (151503/1000000)⟩, ⟨57, false, (398969/1000000)⟩, ⟨27, true, (42983/250000)⟩, ⟨267, true, (68099/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨789, false, (1099/3125)⟩, ⟨237, true, (141333/1000000)⟩, ⟨37, true, (119013/500000)⟩, ⟨578, true, (162029/1000000)⟩, ⟨478, true, (151503/1000000)⟩, ⟨57, false, (398969/1000000)⟩, ⟨27, true, (42983/250000)⟩, ⟨267, true, (68099/500000)⟩, ⟨167, true, (115077/1000000)⟩, ⟨378, true, (59563/500000)⟩, ⟨367, false, (45309/200000)⟩, ⟨236, true, (29067/200000)⟩, ⟨68, true, (172017/1000000)⟩, ⟨689, false, (607851/1000000)⟩, ⟨467, true, (55529/500000)⟩, ⟨26, true, (110139/1000000)⟩, ⟨457, true, (28727/250000)⟩, ⟨36, false, (19937/62500)⟩, ⟨567, true, (144921/1000000)⟩, ⟨679, true, (163171/1000000)⟩, ⟨369, true, (41727/100000)⟩, ⟨367, true, (33511/250000)⟩, ⟨347, true, (84223/500000)⟩, ⟨389, true, (3299/25000)⟩, ⟨368, true, (81313/500000)⟩, ⟨579, true, (220297/1000000)⟩, ⟨139, true, (340247/1000000)⟩, ⟨59, true, (430529/1000000)⟩, ⟨15, true, (202523/500000)⟩, ⟨37, false, (388521/1000000)⟩, ⟨369, false, (555701/1000000)⟩, ⟨13, true, (231563/500000)⟩, ⟨357, true, (4719/31250)⟩, ⟨368, false, (442699/1000000)⟩, ⟨78, true, (172841/1000000)⟩, ⟨57, true, (13509/100000)⟩, ⟨269, true, (17981/100000)⟩, ⟨489, true, (155309/1000000)⟩, ⟨38, true, (67947/500000)⟩, ⟨169, false, (106957/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨19, false, (249/1000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 41, 42, 48, 50, 51, 53, 56, 79, 80, 81, 82, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 0, [76, 21], ⟨39, true, (366947/500000)⟩⟩, ⟨.polynomial 63, [7, 36, 72], ⟨25, true, (200011/500000)⟩⟩, ⟨.polynomial 99, [17, 81, 72], ⟨12, true, (296139/1000000)⟩⟩, ⟨.polynomial 100, [18, 78, 39], ⟨29, true, (382949/1000000)⟩⟩, ⟨.polynomial 64, [6, 85, 26], ⟨34, true, (31217/62500)⟩⟩, ⟨.polynomial 1, [54, 7, 68], ⟨79, false, (124559/250000)⟩⟩, ⟨.polynomial 70, [85, 82, 14], ⟨17, true, (301077/1000000)⟩⟩, ⟨.polynomial 72, [83, 82, 26], ⟨79, true, (349171/1000000)⟩⟩]
def state53 : List Endpoint := [⟨79, true, (349171/1000000)⟩, ⟨17, true, (301077/1000000)⟩, ⟨79, false, (124559/250000)⟩, ⟨34, true, (31217/62500)⟩, ⟨29, true, (382949/1000000)⟩, ⟨12, true, (296139/1000000)⟩, ⟨25, true, (200011/500000)⟩, ⟨39, true, (366947/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 73, [9, 77, 71], ⟨239, true, (327333/1000000)⟩⟩, ⟨.polynomial 113, [31, 30, 23], ⟨346, true, (103387/250000)⟩⟩, ⟨.polynomial 115, [42, 31, 28], ⟨356, true, (429973/1000000)⟩⟩, ⟨.polynomial 77, [75, 20, 68], ⟨138, true, (152563/500000)⟩⟩, ⟨.polynomial 79, [26, 16, 68], ⟨468, true, (355561/1000000)⟩⟩, ⟨.polynomial 80, [31, 16, 69], ⟨568, true, (7999/20000)⟩⟩, ⟨.polynomial 81, [22, 71, 70], ⟨168, true, (301077/1000000)⟩⟩, ⟨.polynomial 2, [98, 93, 12, 53, 65], ⟨28, true, (9923/62500)⟩⟩]
def state54 : List Endpoint := [⟨28, true, (9923/62500)⟩, ⟨168, true, (301077/1000000)⟩, ⟨568, true, (7999/20000)⟩, ⟨468, true, (355561/1000000)⟩, ⟨138, true, (152563/500000)⟩, ⟨356, true, (429973/1000000)⟩, ⟨346, true, (103387/250000)⟩, ⟨239, true, (327333/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 82, [14, 91, 12, 96, 63], ⟨26, true, (110329/1000000)⟩⟩, ⟨.polynomial 111, [19, 92, 16, 93, 11], ⟨36, true, (181417/1000000)⟩⟩, ⟨.polynomial 114, [29, 85, 91, 8, 51], ⟨234, true, (117407/1000000)⟩⟩, ⟨.polynomial 8, [87, 7, 86, 84, 62], ⟨358, true, (19839/200000)⟩⟩, ⟨.polynomial 116, [100, 40, 95, 9, 37], ⟨569, true, (7719/31250)⟩⟩, ⟨.polynomial 13, [14, 84, 13, 85, 50], ⟨179, true, (155649/1000000)⟩⟩, ⟨.polynomial 101, [56, 85, 14, 31, 51], ⟨789, true, (148433/1000000)⟩⟩, ⟨.polynomial 14, [7, 11, 101, 96, 67], ⟨38, true, (13609/100000)⟩⟩]
def state55 : List Endpoint := [⟨38, true, (13609/100000)⟩, ⟨789, true, (148433/1000000)⟩, ⟨179, true, (155649/1000000)⟩, ⟨569, true, (7719/31250)⟩, ⟨358, true, (19839/200000)⟩, ⟨234, true, (117407/1000000)⟩, ⟨36, true, (181417/1000000)⟩, ⟨26, true, (110329/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 102, [23, 85, 51, 90, 72], ⟨359, true, (212973/1000000)⟩⟩, ⟨.polynomial 19, [52, 62, 99, 86, 73], ⟨589, true, (78381/500000)⟩⟩, ⟨.polynomial 86, [98, 28, 42, 109, 97, 21, 77], ⟨247, true, (108821/1000000)⟩⟩, ⟨.polynomial 87, [89, 19, 1, 108, 88, 61, 32], ⟨489, true, (79111/500000)⟩⟩, ⟨.polynomial 88, [13, 55, 14, 105, 88, 103, 74], ⟨156, true, (8823/40000)⟩⟩, ⟨.polynomial 29, [55, 12, 106, 40, 28, 99, 79], ⟨269, true, (180771/1000000)⟩⟩, ⟨.polynomial 89, [112, 94, 46, 61, 111, 95, 73], ⟨57, true, (8463/62500)⟩⟩, ⟨.polynomial 103, [107, 54, 87, 30, 43, 94, 61], ⟨78, true, (86847/500000)⟩⟩]
def state56 : List Endpoint := [⟨78, true, (86847/500000)⟩, ⟨57, true, (8463/62500)⟩, ⟨269, true, (180771/1000000)⟩, ⟨156, true, (8823/40000)⟩, ⟨489, true, (79111/500000)⟩, ⟨247, true, (108821/1000000)⟩, ⟨589, true, (78381/500000)⟩, ⟨359, true, (212973/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 112, [97, 113, 60, 54, 63, 48, 83], ⟨147, true, (97379/500000)⟩⟩, ⟨.polynomial 104, [8, 114, 60, 55, 32, 49, 84], ⟨479, true, (4031/20000)⟩⟩, ⟨.polynomial 34, [117, 92, 25, 113, 33, 104, 87], ⟨136, true, (37963/200000)⟩⟩, ⟨.polynomial 105, [118, 13, 26, 28, 31, 99, 84], ⟨127, true, (89623/500000)⟩⟩, ⟨.polynomial 106, [17, 92, 103, 43, 109, 50, 46], ⟨248, true, (149699/1000000)⟩⟩, ⟨.polynomial 37, [66, 50, 100, 49, 36, 93, 29], ⟨368, false, (435069/1000000)⟩⟩, ⟨.polynomial 107, [63, 62, 101, 24, 13, 94, 51], ⟨357, true, (76357/500000)⟩⟩, ⟨.polynomial 108, [106, 108, 2, 102, 112, 5, 39], ⟨234, true, (117479/1000000)⟩⟩]
def state57 : List Endpoint := [⟨234, true, (117479/1000000)⟩, ⟨357, true, (76357/500000)⟩, ⟨368, false, (435069/1000000)⟩, ⟨248, true, (149699/1000000)⟩, ⟨127, true, (89623/500000)⟩, ⟨136, true, (37963/200000)⟩, ⟨479, true, (4031/20000)⟩, ⟨147, true, (97379/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨234, true, (117479/1000000)⟩, ⟨357, true, (76357/500000)⟩, ⟨368, false, (435069/1000000)⟩, ⟨127, true, (89623/500000)⟩, ⟨136, true, (37963/200000)⟩, ⟨479, true, (4031/20000)⟩, ⟨147, true, (97379/500000)⟩, ⟨78, true, (86847/500000)⟩, ⟨57, true, (8463/62500)⟩, ⟨269, true, (180771/1000000)⟩, ⟨156, true, (8823/40000)⟩, ⟨489, true, (79111/500000)⟩, ⟨247, true, (108821/1000000)⟩, ⟨589, true, (78381/500000)⟩, ⟨38, true, (13609/100000)⟩, ⟨789, true, (148433/1000000)⟩, ⟨179, true, (155649/1000000)⟩, ⟨569, true, (7719/31250)⟩, ⟨358, true, (19839/200000)⟩, ⟨36, true, (181417/1000000)⟩, ⟨26, true, (110329/1000000)⟩, ⟨168, true, (301077/1000000)⟩, ⟨568, true, (7999/20000)⟩, ⟨468, true, (355561/1000000)⟩, ⟨138, true, (152563/500000)⟩, ⟨239, true, (327333/1000000)⟩, ⟨79, true, (349171/1000000)⟩, ⟨17, true, (301077/1000000)⟩, ⟨79, false, (124559/250000)⟩, ⟨34, true, (31217/62500)⟩, ⟨39, true, (366947/500000)⟩, ⟨237, true, (141333/1000000)⟩, ⟨37, true, (119013/500000)⟩, ⟨27, true, (42983/250000)⟩, ⟨167, true, (115077/1000000)⟩, ⟨567, true, (144921/1000000)⟩, ⟨367, true, (33511/250000)⟩, ⟨169, false, (106957/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨19, false, (249/1000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 31, 32, 33, 34, 35, 39, 41, 42, 46, 48, 58, 61, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 92, [33, 8, 69], ⟨25, true, (20017/50000)⟩⟩, ⟨.polynomial 93, [21, 78, 69], ⟨12, true, (296329/1000000)⟩⟩, ⟨.polynomial 38, [22, 75, 11], ⟨29, true, (3841/10000)⟩⟩, ⟨.polynomial 40, [22, 80, 7], ⟨13, true, (58029/125000)⟩⟩, ⟨.polynomial 94, [23, 51, 77], ⟨369, false, (110969/200000)⟩⟩, ⟨.polynomial 109, [52, 31, 66], ⟨37, false, (387091/1000000)⟩⟩, ⟨.polynomial 44, [84, 83, 16], ⟨15, true, (16263/40000)⟩⟩, ⟨.polynomial 45, [85, 80, 24], ⟨59, true, (27063/62500)⟩⟩]
def state58 : List Endpoint := [⟨59, true, (27063/62500)⟩, ⟨15, true, (16263/40000)⟩, ⟨37, false, (387091/1000000)⟩, ⟨369, false, (110969/200000)⟩, ⟨13, true, (58029/125000)⟩, ⟨29, true, (3841/10000)⟩, ⟨12, true, (296329/1000000)⟩, ⟨25, true, (20017/50000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 110, [9, 44, 43], ⟨356, true, (431679/1000000)⟩⟩, ⟨.polynomial 95, [13, 4, 46], ⟨139, false, (9046/15625)⟩⟩, ⟨.polynomial 53, [72, 71, 26], ⟨139, true, (341649/1000000)⟩⟩, ⟨.polynomial 96, [3, 39], ⟨579, true, (111059/500000)⟩⟩, ⟨.polynomial 97, [36, 52], ⟨368, true, (81409/500000)⟩⟩, ⟨.polynomial 98, [37, 3], ⟨389, true, (66223/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [67, 83, 22, 47, 43, 14, 80], ⟨347, true, (85233/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [67, 83, 92, 35, 47, 46, 77], ⟨367, true, (13449/100000)⟩⟩]
def state59 : List Endpoint := [⟨367, true, (13449/100000)⟩, ⟨347, true, (85233/500000)⟩, ⟨389, true, (66223/500000)⟩, ⟨368, true, (81409/500000)⟩, ⟨579, true, (111059/500000)⟩, ⟨139, true, (341649/1000000)⟩, ⟨139, false, (9046/15625)⟩, ⟨356, true, (431679/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [68, 84, 93, 36, 46, 41, 5], ⟨369, true, (52277/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [69, 85, 94, 37, 43, 84, 33], ⟨679, true, (163917/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [68, 3, 97, 50, 96, 9, 56], ⟨567, true, (72689/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,3, true⟩, [66, 2, 92, 38, 66], ⟨36, false, (159023/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,1, false⟩, [67, 81, 46, 52, 68, 59], ⟨17, false, (234003/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [68, 82, 47, 53, 101, 87, 80], ⟨457, true, (1437/12500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [67, 39, 95, 100, 21, 19], ⟨26, true, (13817/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [68, 40, 96, 101, 102, 1, 28], ⟨467, true, (11139/100000)⟩⟩]
def state60 : List Endpoint := [⟨467, true, (11139/100000)⟩, ⟨26, true, (13817/125000)⟩, ⟨457, true, (1437/12500)⟩, ⟨17, false, (234003/500000)⟩, ⟨36, false, (159023/500000)⟩, ⟨567, true, (72689/500000)⟩, ⟨679, true, (163917/1000000)⟩, ⟨369, true, (52277/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [69, 41, 97, 102, 68, 37], ⟨689, false, (607389/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [4, 59, 99, 102, 101, 32], ⟨68, true, (21553/125000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [54, 8, 99, 100, 107, 57, 51], ⟨236, true, (72881/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [70, 33, 30, 39, 98, 92, 51], ⟨378, true, (14917/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [18, 44, 89, 90, 109, 26, 25], ⟨27, true, (172423/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,5, false⟩, [24, 11, 90, 13, 78, 107, 21], ⟨57, false, (396581/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [25, 12, 91, 14, 95, 53, 41], ⟨478, true, (76409/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [26, 13, 92, 15, 49, 53, 44], ⟨578, true, (163559/1000000)⟩⟩]
def state61 : List Endpoint := [⟨578, true, (163559/1000000)⟩, ⟨478, true, (76409/500000)⟩, ⟨57, false, (396581/1000000)⟩, ⟨27, true, (172423/1000000)⟩, ⟨378, true, (14917/125000)⟩, ⟨236, true, (72881/500000)⟩, ⟨68, true, (21553/125000)⟩, ⟨689, false, (607389/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [7, 47, 14, 86, 51, 46, 62], ⟨37, true, (238699/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [8, 48, 15, 87, 6, 104, 58], ⟨237, true, (141773/1000000)⟩⟩, ⟨.polynomial 0, [108, 18], ⟨39, true, (36717/50000)⟩⟩, ⟨.polynomial 63, [6, 43, 104], ⟨25, true, (400831/1000000)⟩⟩, ⟨.polynomial 99, [13, 113, 104], ⟨12, true, (37067/125000)⟩⟩, ⟨.polynomial 100, [14, 110, 46], ⟨29, true, (384307/1000000)⟩⟩, ⟨.polynomial 64, [5, 117, 23], ⟨34, true, (100433/200000)⟩⟩, ⟨.polynomial 1, [86, 6, 100], ⟨79, false, (497563/1000000)⟩⟩]
def state62 : List Endpoint := [⟨79, false, (497563/1000000)⟩, ⟨34, true, (100433/200000)⟩, ⟨29, true, (384307/1000000)⟩, ⟨12, true, (37067/125000)⟩, ⟨25, true, (400831/1000000)⟩, ⟨39, true, (36717/50000)⟩, ⟨237, true, (141773/1000000)⟩, ⟨37, true, (238699/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨79, false, (497563/1000000)⟩, ⟨34, true, (100433/200000)⟩, ⟨29, true, (384307/1000000)⟩, ⟨12, true, (37067/125000)⟩, ⟨25, true, (400831/1000000)⟩, ⟨39, true, (36717/50000)⟩, ⟨237, true, (141773/1000000)⟩, ⟨37, true, (238699/1000000)⟩, ⟨578, true, (163559/1000000)⟩, ⟨478, true, (76409/500000)⟩, ⟨57, false, (396581/1000000)⟩, ⟨27, true, (172423/1000000)⟩, ⟨378, true, (14917/125000)⟩, ⟨236, true, (72881/500000)⟩, ⟨68, true, (21553/125000)⟩, ⟨689, false, (607389/1000000)⟩, ⟨467, true, (11139/100000)⟩, ⟨457, true, (1437/12500)⟩, ⟨36, false, (159023/500000)⟩, ⟨567, true, (72689/500000)⟩, ⟨679, true, (163917/1000000)⟩, ⟨369, true, (52277/125000)⟩, ⟨367, true, (13449/100000)⟩, ⟨347, true, (85233/500000)⟩, ⟨389, true, (66223/500000)⟩, ⟨368, true, (81409/500000)⟩, ⟨579, true, (111059/500000)⟩, ⟨139, true, (341649/1000000)⟩, ⟨59, true, (27063/62500)⟩, ⟨15, true, (16263/40000)⟩, ⟨37, false, (387091/1000000)⟩, ⟨369, false, (110969/200000)⟩, ⟨13, true, (58029/125000)⟩, ⟨357, true, (76357/500000)⟩, ⟨368, false, (435069/1000000)⟩, ⟨78, true, (86847/500000)⟩, ⟨489, true, (79111/500000)⟩, ⟨38, true, (13609/100000)⟩, ⟨168, true, (301077/1000000)⟩, ⟨17, true, (301077/1000000)⟩, ⟨167, true, (115077/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨19, false, (249/1000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 41, 42, 47, 51, 54, 61, 67, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 72, [78, 77, 20], ⟨79, true, (349917/1000000)⟩⟩, ⟨.polynomial 73, [7, 72, 66], ⟨239, true, (327773/1000000)⟩⟩, ⟨.polynomial 113, [25, 24, 18], ⟨346, true, (208173/500000)⟩⟩, ⟨.polynomial 115, [36, 25, 22], ⟨356, true, (216291/500000)⟩⟩, ⟨.polynomial 77, [70, 16, 63], ⟨138, true, (38167/125000)⟩⟩, ⟨.polynomial 79, [21, 14, 63], ⟨468, true, (44651/125000)⟩⟩, ⟨.polynomial 80, [25, 14, 64], ⟨568, true, (401937/1000000)⟩⟩, ⟨.polynomial 2, [92, 87, 10, 44, 59], ⟨28, true, (79469/500000)⟩⟩]
def state63 : List Endpoint := [⟨28, true, (79469/500000)⟩, ⟨568, true, (401937/1000000)⟩, ⟨468, true, (44651/125000)⟩, ⟨138, true, (38167/125000)⟩, ⟨356, true, (216291/500000)⟩, ⟨346, true, (208173/500000)⟩, ⟨239, true, (327773/1000000)⟩, ⟨79, true, (349917/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 82, [12, 85, 10, 90, 57], ⟨26, true, (55317/500000)⟩⟩, ⟨.polynomial 111, [16, 86, 14, 87, 9], ⟨36, true, (181871/1000000)⟩⟩, ⟨.polynomial 114, [23, 79, 85, 7, 44], ⟨234, true, (24031/200000)⟩⟩, ⟨.polynomial 8, [81, 6, 80, 78, 56], ⟨358, true, (3969/40000)⟩⟩, ⟨.polynomial 116, [94, 33, 89, 8, 30], ⟨569, true, (124391/500000)⟩⟩, ⟨.polynomial 13, [52, 78, 12, 79, 43], ⟨179, true, (156403/1000000)⟩⟩, ⟨.polynomial 101, [49, 79, 13, 26, 44], ⟨789, true, (74803/500000)⟩⟩, ⟨.polynomial 14, [7, 10, 95, 90, 61], ⟨38, true, (2128/15625)⟩⟩]
def state64 : List Endpoint := [⟨38, true, (2128/15625)⟩, ⟨789, true, (74803/500000)⟩, ⟨179, true, (156403/1000000)⟩, ⟨569, true, (124391/500000)⟩, ⟨358, true, (3969/40000)⟩, ⟨234, true, (24031/200000)⟩, ⟨36, true, (181871/1000000)⟩, ⟨26, true, (55317/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 102, [21, 79, 44, 84, 66], ⟨359, true, (213779/1000000)⟩⟩, ⟨.polynomial 19, [45, 53, 93, 80, 67], ⟨589, true, (79363/500000)⟩⟩, ⟨.polynomial 86, [92, 25, 35, 103, 91, 19, 71], ⟨247, true, (21847/200000)⟩⟩, ⟨.polynomial 87, [83, 18, 1, 102, 82, 54, 29], ⟨489, true, (160011/1000000)⟩⟩, ⟨.polynomial 88, [58, 48, 13, 99, 82, 97, 68], ⟨156, true, (221637/1000000)⟩⟩, ⟨.polynomial 29, [48, 12, 100, 34, 26, 93, 73], ⟨269, true, (90643/500000)⟩⟩, ⟨.polynomial 89, [106, 88, 39, 54, 105, 89, 67], ⟨57, true, (135581/1000000)⟩⟩, ⟨.polynomial 103, [101, 47, 81, 28, 37, 88, 54], ⟨78, true, (87093/500000)⟩⟩]
def state65 : List Endpoint := [⟨78, true, (87093/500000)⟩, ⟨57, true, (135581/1000000)⟩, ⟨269, true, (90643/500000)⟩, ⟨156, true, (221637/1000000)⟩, ⟨489, true, (160011/1000000)⟩, ⟨247, true, (21847/200000)⟩, ⟨589, true, (79363/500000)⟩, ⟨359, true, (213779/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 112, [91, 107, 53, 47, 56, 41, 77], ⟨147, true, (196161/1000000)⟩⟩, ⟨.polynomial 104, [8, 108, 53, 48, 30, 42, 78], ⟨479, true, (50803/250000)⟩⟩, ⟨.polynomial 34, [111, 86, 24, 107, 31, 98, 81], ⟨136, true, (4749/25000)⟩⟩, ⟨.polynomial 105, [112, 13, 25, 66, 29, 93, 78], ⟨127, true, (89821/500000)⟩⟩, ⟨.polynomial 37, [58, 43, 93, 42, 33, 86, 27], ⟨368, false, (430919/1000000)⟩⟩, ⟨.polynomial 107, [55, 54, 94, 22, 12, 87, 44], ⟨357, true, (19227/125000)⟩⟩, ⟨.polynomial 92, [41, 7, 103], ⟨25, true, (100251/250000)⟩⟩, ⟨.polynomial 93, [22, 112, 103], ⟨12, true, (148317/500000)⟩⟩]
def state66 : List Endpoint := [⟨12, true, (148317/500000)⟩, ⟨25, true, (100251/250000)⟩, ⟨357, true, (19227/125000)⟩, ⟨368, false, (430919/1000000)⟩, ⟨127, true, (89821/500000)⟩, ⟨136, true, (4749/25000)⟩, ⟨479, true, (50803/250000)⟩, ⟨147, true, (196161/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨12, true, (148317/500000)⟩, ⟨25, true, (100251/250000)⟩, ⟨357, true, (19227/125000)⟩, ⟨368, false, (430919/1000000)⟩, ⟨127, true, (89821/500000)⟩, ⟨136, true, (4749/25000)⟩, ⟨479, true, (50803/250000)⟩, ⟨147, true, (196161/1000000)⟩, ⟨78, true, (87093/500000)⟩, ⟨57, true, (135581/1000000)⟩, ⟨269, true, (90643/500000)⟩, ⟨156, true, (221637/1000000)⟩, ⟨489, true, (160011/1000000)⟩, ⟨247, true, (21847/200000)⟩, ⟨589, true, (79363/500000)⟩, ⟨38, true, (2128/15625)⟩, ⟨789, true, (74803/500000)⟩, ⟨179, true, (156403/1000000)⟩, ⟨569, true, (124391/500000)⟩, ⟨358, true, (3969/40000)⟩, ⟨234, true, (24031/200000)⟩, ⟨36, true, (181871/1000000)⟩, ⟨26, true, (55317/500000)⟩, ⟨568, true, (401937/1000000)⟩, ⟨468, true, (44651/125000)⟩, ⟨138, true, (38167/125000)⟩, ⟨239, true, (327773/1000000)⟩, ⟨79, true, (349917/1000000)⟩, ⟨79, false, (497563/1000000)⟩, ⟨34, true, (100433/200000)⟩, ⟨39, true, (36717/50000)⟩, ⟨237, true, (141773/1000000)⟩, ⟨37, true, (238699/1000000)⟩, ⟨27, true, (172423/1000000)⟩, ⟨567, true, (72689/500000)⟩, ⟨367, true, (13449/100000)⟩, ⟨168, true, (301077/1000000)⟩, ⟨17, true, (301077/1000000)⟩, ⟨167, true, (115077/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨19, false, (249/1000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 30, 31, 32, 33, 37, 38, 39, 43, 51, 54, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 38, [22, 75, 10], ⟨29, true, (9623/25000)⟩⟩, ⟨.polynomial 40, [22, 80, 6], ⟨13, true, (464831/1000000)⟩⟩, ⟨.polynomial 94, [23, 51, 77], ⟨369, false, (554391/1000000)⟩⟩, ⟨.polynomial 109, [52, 30, 66], ⟨37, false, (77269/200000)⟩⟩, ⟨.polynomial 44, [84, 83, 15], ⟨15, true, (407637/1000000)⟩⟩, ⟨.polynomial 45, [85, 80, 23], ⟨59, true, (217391/500000)⟩⟩, ⟨.polynomial 110, [8, 41, 40], ⟨356, true, (108421/250000)⟩⟩, ⟨.polynomial 95, [12, 4, 46], ⟨139, false, (115669/200000)⟩⟩]
def state67 : List Endpoint := [⟨139, false, (115669/200000)⟩, ⟨356, true, (108421/250000)⟩, ⟨59, true, (217391/500000)⟩, ⟨15, true, (407637/1000000)⟩, ⟨37, false, (77269/200000)⟩, ⟨369, false, (554391/1000000)⟩, ⟨13, true, (464831/1000000)⟩, ⟨29, true, (9623/25000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 53, [72, 71, 25], ⟨139, true, (342403/1000000)⟩⟩, ⟨.polynomial 96, [3, 37], ⟨579, true, (111657/500000)⟩⟩, ⟨.polynomial 97, [35, 52], ⟨368, true, (16293/100000)⟩⟩, ⟨.polynomial 98, [36, 3], ⟨389, true, (33179/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [67, 83, 21, 45, 41, 32, 80], ⟨347, true, (539/3125)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [67, 83, 92, 35, 45, 44, 77], ⟨367, true, (134729/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [68, 84, 93, 36, 44, 40, 5], ⟨369, true, (104687/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [69, 85, 94, 37, 42, 84, 32], ⟨679, true, (164313/1000000)⟩⟩]
def state68 : List Endpoint := [⟨679, true, (164313/1000000)⟩, ⟨369, true, (104687/250000)⟩, ⟨367, true, (134729/1000000)⟩, ⟨347, true, (539/3125)⟩, ⟨389, true, (33179/250000)⟩, ⟨368, true, (16293/100000)⟩, ⟨579, true, (111657/500000)⟩, ⟨139, true, (342403/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [68, 3, 97, 48, 96, 9, 56], ⟨567, true, (36411/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,3, true⟩, [66, 2, 92, 38, 66], ⟨36, false, (158757/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,1, false⟩, [67, 81, 45, 50, 68, 59], ⟨17, false, (58459/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [68, 82, 46, 51, 101, 87, 80], ⟨457, true, (28747/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [67, 38, 95, 100, 21, 19], ⟨26, true, (22149/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [68, 39, 96, 101, 102, 1, 27], ⟨467, true, (27907/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [69, 40, 97, 102, 68, 36], ⟨689, false, (75889/125000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [4, 61, 99, 102, 101, 31], ⟨68, true, (34529/200000)⟩⟩]
def state69 : List Endpoint := [⟨68, true, (34529/200000)⟩, ⟨689, false, (75889/125000)⟩, ⟨467, true, (27907/250000)⟩, ⟨26, true, (22149/200000)⟩, ⟨457, true, (28747/250000)⟩, ⟨17, false, (58459/125000)⟩, ⟨36, false, (158757/500000)⟩, ⟨567, true, (36411/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [52, 8, 99, 100, 107, 55, 50], ⟨236, true, (145997/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [70, 32, 29, 38, 98, 92, 50], ⟨378, true, (59731/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [18, 43, 89, 90, 109, 26, 25], ⟨27, true, (86343/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,5, false⟩, [24, 11, 90, 13, 78, 107, 21], ⟨57, false, (49399/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [25, 12, 91, 14, 95, 52, 40], ⟨478, true, (76803/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [26, 13, 92, 15, 48, 52, 43], ⟨578, true, (32893/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [7, 46, 14, 86, 51, 45, 60], ⟨37, true, (9563/40000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [8, 47, 15, 87, 6, 104, 57], ⟨237, true, (142023/1000000)⟩⟩]
def state70 : List Endpoint := [⟨237, true, (142023/1000000)⟩, ⟨37, true, (9563/40000)⟩, ⟨578, true, (32893/200000)⟩, ⟨478, true, (76803/500000)⟩, ⟨57, false, (49399/125000)⟩, ⟨27, true, (86343/500000)⟩, ⟨378, true, (59731/500000)⟩, ⟨236, true, (145997/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨237, true, (142023/1000000)⟩, ⟨37, true, (9563/40000)⟩, ⟨578, true, (32893/200000)⟩, ⟨478, true, (76803/500000)⟩, ⟨57, false, (49399/125000)⟩, ⟨27, true, (86343/500000)⟩, ⟨378, true, (59731/500000)⟩, ⟨236, true, (145997/1000000)⟩, ⟨68, true, (34529/200000)⟩, ⟨689, false, (75889/125000)⟩, ⟨467, true, (27907/250000)⟩, ⟨26, true, (22149/200000)⟩, ⟨457, true, (28747/250000)⟩, ⟨36, false, (158757/500000)⟩, ⟨567, true, (36411/250000)⟩, ⟨679, true, (164313/1000000)⟩, ⟨369, true, (104687/250000)⟩, ⟨367, true, (134729/1000000)⟩, ⟨347, true, (539/3125)⟩, ⟨389, true, (33179/250000)⟩, ⟨368, true, (16293/100000)⟩, ⟨579, true, (111657/500000)⟩, ⟨139, true, (342403/1000000)⟩, ⟨59, true, (217391/500000)⟩, ⟨15, true, (407637/1000000)⟩, ⟨37, false, (77269/200000)⟩, ⟨369, false, (554391/1000000)⟩, ⟨13, true, (464831/1000000)⟩, ⟨357, true, (19227/125000)⟩, ⟨368, false, (430919/1000000)⟩, ⟨78, true, (87093/500000)⟩, ⟨57, true, (135581/1000000)⟩, ⟨269, true, (90643/500000)⟩, ⟨489, true, (160011/1000000)⟩, ⟨38, true, (2128/15625)⟩, ⟨168, true, (301077/1000000)⟩, ⟨17, true, (301077/1000000)⟩, ⟨167, true, (115077/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨19, false, (249/1000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35781483568103/125500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 34, 35, 40, 41, 42, 44, 47, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 0, [75, 17], ⟨39, true, (734579/1000000)⟩⟩, ⟨.polynomial 63, [6, 32, 71], ⟨25, true, (401267/1000000)⟩⟩, ⟨.polynomial 99, [13, 80, 71], ⟨12, true, (59349/200000)⟩⟩, ⟨.polynomial 100, [14, 77, 35], ⟨29, true, (385031/1000000)⟩⟩, ⟨.polynomial 64, [5, 84, 22], ⟨34, true, (100911/200000)⟩⟩, ⟨.polynomial 1, [53, 6, 67], ⟨79, false, (497187/1000000)⟩⟩, ⟨.polynomial 72, [81, 80, 21], ⟨79, true, (350313/1000000)⟩⟩, ⟨.polynomial 73, [7, 75, 69], ⟨239, true, (328023/1000000)⟩⟩]
def state71 : List Endpoint := [⟨239, true, (328023/1000000)⟩, ⟨79, true, (350313/1000000)⟩, ⟨79, false, (497187/1000000)⟩, ⟨34, true, (100911/200000)⟩, ⟨29, true, (385031/1000000)⟩, ⟨12, true, (59349/200000)⟩, ⟨25, true, (401267/1000000)⟩, ⟨39, true, (734579/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 113, [26, 25, 18], ⟨346, true, (418837/1000000)⟩⟩, ⟨.polynomial 115, [37, 26, 23], ⟨356, true, (434189/1000000)⟩⟩, ⟨.polynomial 77, [73, 16, 66], ⟨138, true, (152731/500000)⟩⟩, ⟨.polynomial 79, [21, 14, 66], ⟨468, true, (179117/500000)⟩⟩, ⟨.polynomial 80, [26, 14, 67], ⟨568, true, (403109/1000000)⟩⟩, ⟨.polynomial 2, [95, 90, 10, 47, 62], ⟨28, true, (159027/1000000)⟩⟩, ⟨.polynomial 82, [12, 88, 10, 93, 60], ⟨26, true, (55399/500000)⟩⟩, ⟨.polynomial 111, [16, 89, 14, 90, 9], ⟨36, true, (45531/250000)⟩⟩]
def state72 : List Endpoint := [⟨36, true, (45531/250000)⟩, ⟨26, true, (55399/500000)⟩, ⟨28, true, (159027/1000000)⟩, ⟨568, true, (403109/1000000)⟩, ⟨468, true, (179117/500000)⟩, ⟨138, true, (152731/500000)⟩, ⟨356, true, (434189/1000000)⟩, ⟨346, true, (418837/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 114, [23, 82, 88, 7, 45], ⟨234, true, (121901/1000000)⟩⟩, ⟨.polynomial 8, [84, 6, 83, 81, 59], ⟨358, true, (49621/500000)⟩⟩, ⟨.polynomial 116, [97, 34, 92, 8, 31], ⟨569, true, (9993/40000)⟩⟩, ⟨.polynomial 13, [55, 81, 12, 82, 44], ⟨179, true, (98/625)⟩⟩, ⟨.polynomial 101, [50, 82, 13, 26, 45], ⟨789, true, (601/4000)⟩⟩, ⟨.polynomial 14, [7, 10, 98, 93, 64], ⟨38, true, (136249/1000000)⟩⟩, ⟨.polynomial 102, [21, 82, 45, 87, 69], ⟨359, true, (53587/250000)⟩⟩, ⟨.polynomial 19, [46, 56, 96, 83, 70], ⟨589, true, (159989/1000000)⟩⟩]
def state73 : List Endpoint := [⟨589, true, (159989/1000000)⟩, ⟨359, true, (53587/250000)⟩, ⟨38, true, (136249/1000000)⟩, ⟨789, true, (601/4000)⟩, ⟨179, true, (98/625)⟩, ⟨569, true, (9993/40000)⟩, ⟨358, true, (49621/500000)⟩, ⟨234, true, (121901/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 86, [95, 25, 36, 106, 94, 19, 74], ⟨247, true, (109561/1000000)⟩⟩, ⟨.polynomial 87, [86, 18, 1, 105, 85, 55, 29], ⟨489, true, (161079/1000000)⟩⟩, ⟨.polynomial 88, [61, 49, 13, 102, 85, 100, 71], ⟨156, true, (222371/1000000)⟩⟩, ⟨.polynomial 29, [49, 12, 103, 34, 26, 96, 76], ⟨269, true, (36313/200000)⟩⟩, ⟨.polynomial 89, [109, 91, 40, 55, 108, 92, 70], ⟨57, true, (67837/500000)⟩⟩, ⟨.polynomial 103, [104, 48, 84, 28, 37, 91, 55], ⟨78, true, (174451/1000000)⟩⟩, ⟨.polynomial 112, [94, 110, 54, 48, 57, 42, 80], ⟨147, true, (98699/500000)⟩⟩, ⟨.polynomial 104, [8, 111, 54, 49, 30, 43, 81], ⟨479, true, (204671/1000000)⟩⟩]
def state74 : List Endpoint := [⟨479, true, (204671/1000000)⟩, ⟨147, true, (98699/500000)⟩, ⟨78, true, (174451/1000000)⟩, ⟨57, true, (67837/500000)⟩, ⟨269, true, (36313/200000)⟩, ⟨156, true, (222371/1000000)⟩, ⟨489, true, (161079/1000000)⟩, ⟨247, true, (109561/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨479, true, (204671/1000000)⟩, ⟨147, true, (98699/500000)⟩, ⟨78, true, (174451/1000000)⟩, ⟨57, true, (67837/500000)⟩, ⟨269, true, (36313/200000)⟩, ⟨156, true, (222371/1000000)⟩, ⟨489, true, (161079/1000000)⟩, ⟨247, true, (109561/1000000)⟩, ⟨589, true, (159989/1000000)⟩, ⟨359, true, (53587/250000)⟩, ⟨38, true, (136249/1000000)⟩, ⟨789, true, (601/4000)⟩, ⟨179, true, (98/625)⟩, ⟨569, true, (9993/40000)⟩, ⟨358, true, (49621/500000)⟩, ⟨234, true, (121901/1000000)⟩, ⟨36, true, (45531/250000)⟩, ⟨26, true, (55399/500000)⟩, ⟨568, true, (403109/1000000)⟩, ⟨468, true, (179117/500000)⟩, ⟨138, true, (152731/500000)⟩, ⟨239, true, (328023/1000000)⟩, ⟨79, true, (350313/1000000)⟩, ⟨79, false, (497187/1000000)⟩, ⟨34, true, (100911/200000)⟩, ⟨29, true, (385031/1000000)⟩, ⟨39, true, (734579/1000000)⟩, ⟨237, true, (142023/1000000)⟩, ⟨37, true, (9563/40000)⟩, ⟨27, true, (86343/500000)⟩, ⟨68, true, (34529/200000)⟩, ⟨689, false, (75889/125000)⟩, ⟨567, true, (36411/250000)⟩, ⟨367, true, (134729/1000000)⟩, ⟨368, true, (16293/100000)⟩, ⟨579, true, (111657/500000)⟩, ⟨37, false, (77269/200000)⟩, ⟨17, true, (301077/1000000)⟩, ⟨167, true, (115077/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨19, false, (249/1000)⟩, ⟨168, false, (15029365859/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 24, 25, 26, 27, 28, 31, 32, 33, 37, 40, 41, 46, 49, 52, 53, 57, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 34, [82, 58, 21, 78, 26, 69, 53], ⟨136, true, (190041/1000000)⟩⟩, ⟨.polynomial 105, [83, 13, 22, 38, 26, 64, 50], ⟨127, true, (179859/1000000)⟩⟩, ⟨.polynomial 37, [38, 33, 64, 32, 28, 58, 24], ⟨368, false, (428711/1000000)⟩⟩, ⟨.polynomial 107, [38, 37, 65, 21, 12, 59, 34], ⟨357, true, (30903/200000)⟩⟩, ⟨.polynomial 92, [33, 7, 74], ⟨25, true, (5017/12500)⟩⟩, ⟨.polynomial 93, [22, 83, 74], ⟨12, true, (148399/500000)⟩⟩, ⟨.polynomial 38, [23, 80, 10], ⟨29, true, (385363/1000000)⟩⟩, ⟨.polynomial 40, [23, 85, 6], ⟨13, true, (93033/200000)⟩⟩]
def state75 : List Endpoint := [⟨13, true, (93033/200000)⟩, ⟨29, true, (385363/1000000)⟩, ⟨12, true, (148399/500000)⟩, ⟨25, true, (5017/12500)⟩, ⟨357, true, (30903/200000)⟩, ⟨368, false, (428711/1000000)⟩, ⟨127, true, (179859/1000000)⟩, ⟨136, true, (190041/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 94, [24, 57, 82], ⟨369, false, (277069/500000)⟩⟩, ⟨.polynomial 109, [58, 31, 71], ⟨37, false, (385949/1000000)⟩⟩, ⟨.polynomial 44, [89, 88, 15], ⟨15, true, (408371/1000000)⟩⟩, ⟨.polynomial 45, [90, 85, 24], ⟨59, true, (17433/40000)⟩⟩, ⟨.polynomial 110, [8, 45, 44], ⟨356, true, (54361/125000)⟩⟩, ⟨.polynomial 95, [12, 4, 52], ⟨139, false, (578011/1000000)⟩⟩, ⟨.polynomial 53, [77, 76, 26], ⟨139, true, (857/2500)⟩⟩, ⟨.polynomial 96, [3, 38], ⟨579, true, (22401/100000)⟩⟩]
def state76 : List Endpoint := [⟨579, true, (22401/100000)⟩, ⟨139, true, (857/2500)⟩, ⟨139, false, (578011/1000000)⟩, ⟨356, true, (54361/125000)⟩, ⟨59, true, (17433/40000)⟩, ⟨15, true, (408371/1000000)⟩, ⟨37, false, (385949/1000000)⟩, ⟨369, false, (277069/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 97, [36, 58], ⟨368, true, (81499/500000)⟩⟩, ⟨.polynomial 98, [37, 3], ⟨389, true, (132871/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [73, 88, 21, 47, 42, 33, 85], ⟨347, true, (173877/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [73, 88, 97, 36, 47, 46, 82], ⟨367, true, (134863/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [74, 89, 98, 37, 46, 41, 5], ⟨369, true, (419039/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [75, 90, 99, 38, 43, 89, 33], ⟨679, true, (41131/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [74, 3, 102, 50, 101, 9, 62], ⟨567, true, (72901/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,3, true⟩, [72, 2, 97, 39, 72], ⟨36, false, (317223/1000000)⟩⟩]
def state77 : List Endpoint := [⟨36, false, (317223/1000000)⟩, ⟨567, true, (72901/500000)⟩, ⟨679, true, (41131/250000)⟩, ⟨369, true, (419039/1000000)⟩, ⟨367, true, (134863/1000000)⟩, ⟨347, true, (173877/1000000)⟩, ⟨389, true, (132871/1000000)⟩, ⟨368, true, (81499/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 0,1, false⟩, [73, 86, 46, 52, 74, 65], ⟨17, false, (233743/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [74, 87, 47, 53, 106, 92, 85], ⟨457, true, (57501/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [73, 39, 100, 105, 21, 19], ⟨26, true, (55429/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [74, 40, 101, 106, 107, 1, 27], ⟨467, true, (27959/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [75, 41, 102, 107, 74, 36], ⟨689, false, (303467/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [4, 67, 104, 107, 106, 31], ⟨68, true, (86383/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [53, 8, 104, 105, 112, 57, 51], ⟨236, true, (146131/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [76, 32, 29, 38, 103, 97, 51], ⟨378, true, (119557/1000000)⟩⟩]
def state78 : List Endpoint := [⟨378, true, (119557/1000000)⟩, ⟨236, true, (146131/1000000)⟩, ⟨68, true, (86383/500000)⟩, ⟨689, false, (303467/500000)⟩, ⟨467, true, (27959/250000)⟩, ⟨26, true, (55429/500000)⟩, ⟨457, true, (57501/500000)⟩, ⟨17, false, (233743/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [18, 44, 94, 95, 114, 26, 25], ⟨27, true, (17283/100000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,5, false⟩, [24, 11, 95, 13, 84, 112, 21], ⟨57, false, (394401/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [25, 12, 96, 14, 100, 53, 40], ⟨478, true, (77041/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [26, 13, 97, 15, 49, 53, 43], ⟨578, true, (165023/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [7, 47, 14, 92, 52, 46, 62], ⟨37, true, (239287/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [8, 48, 15, 93, 6, 109, 58], ⟨237, true, (28433/200000)⟩⟩, ⟨.polynomial 0, [113, 18], ⟨39, true, (734713/1000000)⟩⟩, ⟨.polynomial 63, [6, 42, 109], ⟨25, true, (12547/31250)⟩⟩]
def state79 : List Endpoint := [⟨25, true, (12547/31250)⟩, ⟨39, true, (734713/1000000)⟩, ⟨237, true, (28433/200000)⟩, ⟨37, true, (239287/1000000)⟩, ⟨578, true, (165023/1000000)⟩, ⟨478, true, (77041/500000)⟩, ⟨57, false, (394401/1000000)⟩, ⟨27, true, (17283/100000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨25, true, (12547/31250)⟩, ⟨39, true, (734713/1000000)⟩, ⟨237, true, (28433/200000)⟩, ⟨37, true, (239287/1000000)⟩, ⟨578, true, (165023/1000000)⟩, ⟨478, true, (77041/500000)⟩, ⟨57, false, (394401/1000000)⟩, ⟨27, true, (17283/100000)⟩, ⟨378, true, (119557/1000000)⟩, ⟨236, true, (146131/1000000)⟩, ⟨68, true, (86383/500000)⟩, ⟨689, false, (303467/500000)⟩, ⟨467, true, (27959/250000)⟩, ⟨26, true, (55429/500000)⟩, ⟨457, true, (57501/500000)⟩, ⟨36, false, (317223/1000000)⟩, ⟨567, true, (72901/500000)⟩, ⟨679, true, (41131/250000)⟩, ⟨369, true, (419039/1000000)⟩, ⟨367, true, (134863/1000000)⟩, ⟨347, true, (173877/1000000)⟩, ⟨389, true, (132871/1000000)⟩, ⟨368, true, (81499/500000)⟩, ⟨579, true, (22401/100000)⟩, ⟨139, true, (857/2500)⟩, ⟨59, true, (17433/40000)⟩, ⟨15, true, (408371/1000000)⟩, ⟨37, false, (385949/1000000)⟩, ⟨369, false, (277069/500000)⟩, ⟨13, true, (93033/200000)⟩, ⟨357, true, (30903/200000)⟩, ⟨368, false, (428711/1000000)⟩, ⟨78, true, (174451/1000000)⟩, ⟨269, true, (36313/200000)⟩, ⟨489, true, (161079/1000000)⟩, ⟨38, true, (136249/1000000)⟩, ⟨17, true, (301077/1000000)⟩, ⟨167, true, (115077/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨19, false, (249/1000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (26152696417/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 36, 37, 42, 44, 46, 50, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 99, [13, 76, 67], ⟨12, true, (148429/500000)⟩⟩, ⟨.polynomial 100, [14, 73, 34], ⟨29, true, (385423/1000000)⟩⟩, ⟨.polynomial 64, [5, 80, 22], ⟨34, true, (126541/250000)⟩⟩, ⟨.polynomial 1, [50, 6, 63], ⟨79, false, (19879/40000)⟩⟩, ⟨.polynomial 72, [77, 76, 21], ⟨79, true, (87631/250000)⟩⟩, ⟨.polynomial 73, [7, 71, 65], ⟨239, true, (65633/200000)⟩⟩, ⟨.polynomial 113, [26, 25, 18], ⟨346, true, (13143/31250)⟩⟩, ⟨.polynomial 115, [37, 26, 23], ⟨356, true, (21759/50000)⟩⟩]
def state80 : List Endpoint := [⟨356, true, (21759/50000)⟩, ⟨346, true, (13143/31250)⟩, ⟨239, true, (65633/200000)⟩, ⟨79, true, (87631/250000)⟩, ⟨79, false, (19879/40000)⟩, ⟨34, true, (126541/250000)⟩, ⟨29, true, (385423/1000000)⟩, ⟨12, true, (148429/500000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 77, [69, 16, 63], ⟨138, true, (305557/1000000)⟩⟩, ⟨.polynomial 79, [21, 14, 63], ⟨468, true, (179459/500000)⟩⟩, ⟨.polynomial 80, [26, 14, 64], ⟨568, true, (16153/40000)⟩⟩, ⟨.polynomial 2, [91, 86, 10, 46, 59], ⟨28, true, (39769/250000)⟩⟩, ⟨.polynomial 82, [12, 84, 10, 89, 57], ⟨26, true, (55443/500000)⟩⟩, ⟨.polynomial 111, [16, 85, 14, 86, 9], ⟨36, true, (91133/500000)⟩⟩, ⟨.polynomial 114, [23, 78, 84, 7, 45], ⟨234, true, (24587/200000)⟩⟩, ⟨.polynomial 116, [92, 33, 87, 7, 30], ⟨569, true, (25043/100000)⟩⟩]
def state81 : List Endpoint := [⟨569, true, (25043/100000)⟩, ⟨234, true, (24587/200000)⟩, ⟨36, true, (91133/500000)⟩, ⟨26, true, (55443/500000)⟩, ⟨28, true, (39769/250000)⟩, ⟨568, true, (16153/40000)⟩, ⟨468, true, (179459/500000)⟩, ⟨138, true, (305557/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 13, [52, 76, 11, 77, 43], ⟨179, true, (39253/250000)⟩⟩, ⟨.polynomial 101, [49, 77, 12, 25, 44], ⟨789, true, (150619/1000000)⟩⟩, ⟨.polynomial 14, [6, 9, 93, 88, 60], ⟨38, true, (27257/200000)⟩⟩, ⟨.polynomial 102, [20, 77, 44, 82, 65], ⟨359, true, (107341/500000)⟩⟩, ⟨.polynomial 19, [45, 54, 91, 78, 66], ⟨589, true, (20093/125000)⟩⟩, ⟨.polynomial 86, [90, 24, 35, 101, 89, 18, 70], ⟨247, true, (27443/250000)⟩⟩, ⟨.polynomial 87, [81, 17, 1, 100, 80, 54, 28], ⟨489, true, (40423/250000)⟩⟩, ⟨.polynomial 29, [47, 10, 97, 32, 24, 90, 71], ⟨269, true, (36343/200000)⟩⟩]
def state82 : List Endpoint := [⟨269, true, (36343/200000)⟩, ⟨489, true, (40423/250000)⟩, ⟨247, true, (27443/250000)⟩, ⟨589, true, (20093/125000)⟩, ⟨359, true, (107341/500000)⟩, ⟨38, true, (27257/200000)⟩, ⟨789, true, (150619/1000000)⟩, ⟨179, true, (39253/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 89, [103, 85, 38, 53, 102, 86, 65], ⟨57, true, (5429/40000)⟩⟩, ⟨.polynomial 103, [98, 46, 79, 26, 35, 85, 53], ⟨78, true, (873/5000)⟩⟩, ⟨.polynomial 112, [88, 104, 52, 46, 55, 40, 75], ⟨147, true, (39649/200000)⟩⟩, ⟨.polynomial 104, [7, 105, 52, 47, 28, 41, 76], ⟨479, true, (51409/250000)⟩⟩, ⟨.polynomial 34, [108, 84, 22, 104, 29, 95, 79], ⟨136, true, (95043/500000)⟩⟩, ⟨.polynomial 105, [109, 12, 23, 65, 27, 90, 76], ⟨127, true, (89989/500000)⟩⟩, ⟨.polynomial 107, [53, 52, 90, 19, 10, 84, 41], ⟨357, true, (154933/1000000)⟩⟩, ⟨.polynomial 92, [38, 6, 99], ⟨25, true, (80311/200000)⟩⟩]
def state83 : List Endpoint := [⟨25, true, (80311/200000)⟩, ⟨357, true, (154933/1000000)⟩, ⟨127, true, (89989/500000)⟩, ⟨136, true, (95043/500000)⟩, ⟨479, true, (51409/250000)⟩, ⟨147, true, (39649/200000)⟩, ⟨78, true, (873/5000)⟩, ⟨57, true, (5429/40000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨25, true, (80311/200000)⟩, ⟨357, true, (154933/1000000)⟩, ⟨127, true, (89989/500000)⟩, ⟨136, true, (95043/500000)⟩, ⟨479, true, (51409/250000)⟩, ⟨147, true, (39649/200000)⟩, ⟨78, true, (873/5000)⟩, ⟨57, true, (5429/40000)⟩, ⟨269, true, (36343/200000)⟩, ⟨489, true, (40423/250000)⟩, ⟨247, true, (27443/250000)⟩, ⟨589, true, (20093/125000)⟩, ⟨38, true, (27257/200000)⟩, ⟨789, true, (150619/1000000)⟩, ⟨179, true, (39253/250000)⟩, ⟨569, true, (25043/100000)⟩, ⟨234, true, (24587/200000)⟩, ⟨36, true, (91133/500000)⟩, ⟨26, true, (55443/500000)⟩, ⟨468, true, (179459/500000)⟩, ⟨138, true, (305557/1000000)⟩, ⟨239, true, (65633/200000)⟩, ⟨79, true, (87631/250000)⟩, ⟨79, false, (19879/40000)⟩, ⟨34, true, (126541/250000)⟩, ⟨39, true, (734713/1000000)⟩, ⟨237, true, (28433/200000)⟩, ⟨37, true, (239287/1000000)⟩, ⟨27, true, (17283/100000)⟩, ⟨567, true, (72901/500000)⟩, ⟨367, true, (134863/1000000)⟩, ⟨17, true, (301077/1000000)⟩, ⟨167, true, (115077/1000000)⟩, ⟨169, false, (106957/500000)⟩, ⟨456, true, (17797/125000)⟩, ⟨19, false, (249/1000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010428613/31500500000)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 28, 29, 33, 34, 35, 39, 48, 51, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 93, [18, 65, 57], ⟨12, true, (148443/500000)⟩⟩, ⟨.polynomial 38, [19, 62, 9], ⟨29, true, (385601/1000000)⟩⟩, ⟨.polynomial 94, [19, 42, 63], ⟨369, false, (138499/250000)⟩⟩, ⟨.polynomial 109, [43, 25, 54], ⟨37, false, (192869/500000)⟩⟩, ⟨.polynomial 45, [70, 65, 19], ⟨59, true, (43643/100000)⟩⟩, ⟨.polynomial 110, [6, 35, 34], ⟨356, true, (217799/500000)⟩⟩, ⟨.polynomial 95, [9, 3, 39], ⟨139, false, (18057/31250)⟩⟩, ⟨.polynomial 53, [59, 58, 21], ⟨139, true, (85753/250000)⟩⟩]
def state84 : List Endpoint := [⟨139, true, (85753/250000)⟩, ⟨139, false, (18057/31250)⟩, ⟨356, true, (217799/500000)⟩, ⟨59, true, (43643/100000)⟩, ⟨37, false, (192869/500000)⟩, ⟨369, false, (138499/250000)⟩, ⟨29, true, (385601/1000000)⟩, ⟨12, true, (148443/500000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 98, [28, 1], ⟨389, true, (16621/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [55, 67, 16, 37, 33, 25, 64], ⟨347, true, (17473/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [55, 67, 75, 28, 37, 36, 62], ⟨367, true, (134939/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [56, 68, 76, 29, 36, 32, 3], ⟨369, true, (262/625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [57, 69, 77, 30, 34, 68, 26], ⟨679, true, (41159/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [56, 3, 80, 40, 79, 7, 47], ⟨567, true, (29179/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,3, true⟩, [54, 2, 75, 31, 54], ⟨36, false, (158531/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,1, false⟩, [55, 66, 37, 42, 56, 50], ⟨17, false, (467381/1000000)⟩⟩]
def state85 : List Endpoint := [⟨17, false, (467381/1000000)⟩, ⟨36, false, (158531/500000)⟩, ⟨567, true, (29179/200000)⟩, ⟨679, true, (41159/250000)⟩, ⟨369, true, (262/625)⟩, ⟨367, true, (134939/1000000)⟩, ⟨347, true, (17473/100000)⟩, ⟨389, true, (16621/125000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [56, 67, 38, 43, 84, 71, 66], ⟨457, true, (11501/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [55, 32, 78, 83, 17, 15], ⟨26, true, (110919/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [56, 33, 79, 84, 85, 1, 22], ⟨467, true, (111973/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [57, 34, 80, 85, 56, 30], ⟨689, false, (151707/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [4, 52, 82, 85, 84, 26], ⟨68, true, (34567/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [44, 8, 82, 83, 90, 47, 42], ⟨236, true, (146207/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 27, 24, 32, 81, 76, 42], ⟨378, true, (5981/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,2, false⟩, [16, 37, 74, 75, 92, 22, 21], ⟨27, true, (43227/250000)⟩⟩]
def state86 : List Endpoint := [⟨27, true, (43227/250000)⟩, ⟨378, true, (5981/50000)⟩, ⟨236, true, (146207/1000000)⟩, ⟨68, true, (34567/200000)⟩, ⟨689, false, (151707/250000)⟩, ⟨467, true, (111973/1000000)⟩, ⟨26, true, (110919/1000000)⟩, ⟨457, true, (11501/100000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨27, true, (43227/250000)⟩, ⟨378, true, (5981/50000)⟩, ⟨236, true, (146207/1000000)⟩, ⟨68, true, (34567/200000)⟩, ⟨689, false, (151707/250000)⟩, ⟨467, true, (111973/1000000)⟩, ⟨26, true, (110919/1000000)⟩, ⟨457, true, (11501/100000)⟩, ⟨36, false, (158531/500000)⟩, ⟨567, true, (29179/200000)⟩, ⟨679, true, (41159/250000)⟩, ⟨369, true, (262/625)⟩, ⟨367, true, (134939/1000000)⟩, ⟨347, true, (17473/100000)⟩, ⟨389, true, (16621/125000)⟩, ⟨139, true, (85753/250000)⟩, ⟨59, true, (43643/100000)⟩, ⟨37, false, (192869/500000)⟩, ⟨369, false, (138499/250000)⟩, ⟨357, true, (154933/1000000)⟩, ⟨78, true, (873/5000)⟩, ⟨57, true, (5429/40000)⟩, ⟨269, true, (36343/200000)⟩, ⟨489, true, (40423/250000)⟩, ⟨38, true, (27257/200000)⟩, ⟨789, true, (150619/1000000)⟩, ⟨36, true, (91133/500000)⟩, ⟨468, true, (179459/500000)⟩, ⟨239, true, (65633/200000)⟩, ⟨39, true, (734713/1000000)⟩, ⟨17, true, (301077/1000000)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (26405392173/31500500000)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (141943953/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (32144831328029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 25, 30, 31, 32, 33, 36, 37, 41, 43, 45, 49, 55, 61, 62, 63, 64, 65, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 4,8, true⟩, [18, 10, 43, 12, 46, 27, 23], ⟨478, true, (154371/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,3, false⟩, [5, 26, 11, 40, 27, 25, 30], ⟨37, true, (23941/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [6, 27, 12, 41, 4, 53, 30], ⟨237, true, (71123/500000)⟩⟩, ⟨.polynomial 0, [57, 15], ⟨39, true, (734789/1000000)⟩⟩, ⟨.polynomial 63, [4, 25, 54], ⟨25, true, (401633/1000000)⟩⟩, ⟨.polynomial 100, [11, 58, 27], ⟨29, true, (192817/500000)⟩⟩, ⟨.polynomial 64, [4, 65, 19], ⟨34, true, (25357/50000)⟩⟩, ⟨.polynomial 1, [41, 5, 50], ⟨79, false, (124213/250000)⟩⟩]
def state87 : List Endpoint := [⟨79, false, (124213/250000)⟩, ⟨34, true, (25357/50000)⟩, ⟨29, true, (192817/500000)⟩, ⟨25, true, (401633/1000000)⟩, ⟨39, true, (734789/1000000)⟩, ⟨237, true, (71123/500000)⟩, ⟨37, true, (23941/100000)⟩, ⟨478, true, (154371/1000000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 72, [62, 61, 18], ⟨79, true, (87659/250000)⟩⟩, ⟨.polynomial 73, [6, 57, 52], ⟨239, true, (164123/500000)⟩⟩, ⟨.polynomial 115, [29, 22, 19], ⟨356, true, (435767/1000000)⟩⟩, ⟨.polynomial 79, [16, 10, 50], ⟨468, true, (22459/62500)⟩⟩, ⟨.polynomial 82, [7, 65, 6, 70, 44], ⟨26, true, (55467/500000)⟩⟩, ⟨.polynomial 111, [11, 66, 9, 67, 5], ⟨36, true, (182349/1000000)⟩⟩, ⟨.polynomial 116, [72, 25, 67, 3, 22], ⟨569, true, (250777/1000000)⟩⟩, ⟨.polynomial 13, [45, 58, 6, 59, 32], ⟨179, true, (1257/8000)⟩⟩]
def state88 : List Endpoint := [⟨179, true, (1257/8000)⟩, ⟨569, true, (250777/1000000)⟩, ⟨36, true, (182349/1000000)⟩, ⟨26, true, (55467/500000)⟩, ⟨468, true, (22459/62500)⟩, ⟨356, true, (435767/1000000)⟩, ⟨239, true, (164123/500000)⟩, ⟨79, true, (87659/250000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 101, [36, 59, 7, 17, 33], ⟨789, true, (15083/100000)⟩⟩, ⟨.polynomial 102, [13, 59, 33, 62, 50], ⟨359, true, (1719/8000)⟩⟩, ⟨.polynomial 19, [34, 41, 70, 60, 51], ⟨589, true, (161179/1000000)⟩⟩, ⟨.polynomial 29, [34, 6, 74, 21, 15, 68, 54], ⟨269, true, (181797/1000000)⟩⟩, ⟨.polynomial 103, [74, 34, 59, 16, 23, 63, 38], ⟨78, true, (34937/200000)⟩⟩, ⟨.polynomial 104, [3, 80, 37, 34, 17, 28, 57], ⟨479, true, (103109/500000)⟩⟩, ⟨.polynomial 34, [83, 62, 12, 79, 18, 71, 59], ⟨136, true, (5941/31250)⟩⟩, ⟨.polynomial 93, [10, 80, 72], ⟨12, true, (148467/500000)⟩⟩]
def state89 : List Endpoint := [⟨12, true, (148467/500000)⟩, ⟨136, true, (5941/31250)⟩, ⟨479, true, (103109/500000)⟩, ⟨78, true, (34937/200000)⟩, ⟨269, true, (181797/1000000)⟩, ⟨589, true, (161179/1000000)⟩, ⟨359, true, (1719/8000)⟩, ⟨789, true, (15083/100000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨12, true, (148467/500000)⟩, ⟨136, true, (5941/31250)⟩, ⟨479, true, (103109/500000)⟩, ⟨78, true, (34937/200000)⟩, ⟨269, true, (181797/1000000)⟩, ⟨589, true, (161179/1000000)⟩, ⟨789, true, (15083/100000)⟩, ⟨179, true, (1257/8000)⟩, ⟨569, true, (250777/1000000)⟩, ⟨36, true, (182349/1000000)⟩, ⟨26, true, (55467/500000)⟩, ⟨468, true, (22459/62500)⟩, ⟨239, true, (164123/500000)⟩, ⟨79, true, (87659/250000)⟩, ⟨79, false, (124213/250000)⟩, ⟨34, true, (25357/50000)⟩, ⟨39, true, (734789/1000000)⟩, ⟨237, true, (71123/500000)⟩, ⟨37, true, (23941/100000)⟩, ⟨478, true, (154371/1000000)⟩, ⟨17, true, (301077/1000000)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨39, false, (52244304203/63001000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (5490071387/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 21, 22, 23, 54, 55, 56, 58, 62, 63, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 93, [24, 10, 33], ⟨16, false, (229473/1000000)⟩⟩, ⟨.polynomial 38, [11, 38, 5], ⟨29, true, (385731/1000000)⟩⟩, ⟨.polynomial 40, [11, 42, 3], ⟨13, true, (465461/1000000)⟩⟩, ⟨.polynomial 43, [45, 6, 22], ⟨48, true, (52757/125000)⟩⟩, ⟨.polynomial 45, [45, 41, 12], ⟨59, true, (436777/1000000)⟩⟩, ⟨.polynomial 53, [34, 33, 12], ⟨139, true, (549/1600)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [30, 39, 46, 16, 19, 38, 13], ⟨679, true, (20587/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [30, 35, 20, 25, 50, 38, 34], ⟨457, true, (57507/500000)⟩⟩]
def state90 : List Endpoint := [⟨457, true, (57507/500000)⟩, ⟨679, true, (20587/125000)⟩, ⟨139, true, (549/1600)⟩, ⟨59, true, (436777/1000000)⟩, ⟨48, true, (52757/125000)⟩, ⟨13, true, (465461/1000000)⟩, ⟨29, true, (385731/1000000)⟩, ⟨16, false, (229473/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 4,7, true⟩, [30, 16, 45, 49, 50, 0, 10], ⟨467, true, (22411/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 8,9, true⟩, [31, 17, 46, 50, 30, 14], ⟨689, false, (606767/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [24, 3, 47, 48, 54, 27, 22], ⟨236, true, (117/800)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [1, 17, 4, 36, 0, 46, 23], ⟨237, true, (142293/1000000)⟩⟩]
def state91 : List Endpoint := [⟨237, true, (142293/1000000)⟩, ⟨236, true, (117/800)⟩, ⟨689, false, (606767/1000000)⟩, ⟨467, true, (22411/200000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-385731/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-148467/500000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-25357/50000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-734789/1000000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-465461/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-52757/125000),[])]
def factor6 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-436777/1000000),[])]
def factor9 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-164123/500000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-549/1600),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-22459/62500),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-250777/1000000),[])]
def factor16 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[5, 6]), (1,[0, 6]), ((229473/1000000),[])]
def factor18 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-5941/31250),[])]
def factor19 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-142293/1000000),[])]
def factor20 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-301077/1000000),[])]
def factor21 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-34937/200000),[])]
def factor22 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-22411/200000),[])]
def factor24 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-87659/250000),[])]
def factor31 : Polynomial := [(1,[5]),(-1,[3])]
def factor32 : Polynomial := [(1,[2]),(-1,[4])]
def factor33 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor34 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (385731/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((385731/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (148467/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((148467/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (25357/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((25357/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (734789/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((734789/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (465461/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((465461/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (52757/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((52757/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (436777/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((436777/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (164123/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((164123/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (549/1600)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((549/1600):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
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
  · have he := hb (⟨468, true, (22459/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((22459/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (250777/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((250777/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, false, (229473/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,6)) ≤ (((229473/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (5941/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((5941/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (142293/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((142293/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (301077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((301077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (34937/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((34937/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (22411/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((22411/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (87659/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((87659/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.projected_budgets.2.t2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((31/251),(36499/200000)), ((18531/40000),(548249/1000000)), ((768709/1000000),(431979/500000)), ((173273/250000),(214211/250000)), ((36823/50000),(431979/500000)), ((163501/200000),(214211/250000)), ((81013/500000),(211653/1000000)), ((356427/1000000),(433987/1000000)), ((14401/31250),(74103/125000)), ((358371/1000000),(280217/500000)), ((57857/62500),1), ((48221/250000),(454439/1000000)), ((226857/1000000),(91723/250000)), ((970843/1000000),1)]

def box0 : Box := [((31/251),(172723/500000)), ((19717/50000),(31657/55000)), ((768709/1000000),(220/251)), ((527787/1000000),(220/251)), ((529671/1000000),(220/251)), ((63939/100000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(678587/1000000)), ((146783/500000),(325673/500000)), ((702049/1000000),1), ((31/251),(250957/500000)), ((31/251),(494063/1000000)), ((178443/200000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(145721/500000)⟩, ⟨1,0,false,(36061/100000)⟩, ⟨1,1,true,(19717/50000)⟩, ⟨1,5,true,(63939/100000)⟩, ⟨2,3,true,(527787/1000000)⟩, ⟨3,2,true,(768709/1000000)⟩, ⟨3,13,true,(178443/200000)⟩, ⟨4,0,false,(172723/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(36499/200000)), ((19717/50000),(31657/55000)), ((768709/1000000),(220/251)), ((545561/1000000),(220/251)), ((155457/250000),(220/251)), ((163501/200000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(678587/1000000)), ((146783/500000),(325673/500000)), ((921661/1000000),1), ((31/251),(454439/1000000)), ((31/251),(494063/1000000)), ((178443/200000),1)]
def cutGroup1 : List Cut := [⟨4,5,true,(327277/500000)⟩, ⟨5,3,true,(545561/1000000)⟩, ⟨5,11,false,(454439/1000000)⟩, ⟨6,10,true,(79179/100000)⟩, ⟨7,0,false,(36499/200000)⟩, ⟨7,5,true,(163501/200000)⟩, ⟨7,10,true,(921661/1000000)⟩, ⟨8,4,true,(155457/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(36499/200000)), ((19717/50000),(548249/1000000)), ((768709/1000000),(431979/500000)), ((297487/500000),(220/251)), ((36823/50000),(220/251)), ((163501/200000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(678587/1000000)), ((146783/500000),(325673/500000)), ((57857/62500),1), ((48221/250000),(454439/1000000)), ((226857/1000000),(94543/250000)), ((178443/200000),1)]
def cutGroup2 : List Cut := [⟨8,12,false,(94543/250000)⟩, ⟨9,11,true,(48221/250000)⟩, ⟨10,1,false,(548249/1000000)⟩, ⟨11,2,false,(431979/500000)⟩, ⟨11,3,true,(297487/500000)⟩, ⟨11,10,true,(57857/62500)⟩, ⟨12,12,true,(226857/1000000)⟩, ⟨13,4,true,(36823/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(36499/200000)), ((19717/50000),(548249/1000000)), ((768709/1000000),(431979/500000)), ((299393/500000),(220/251)), ((36823/50000),(220/251)), ((163501/200000),(214211/250000)), ((126817/1000000),(71509/250000)), ((88279/250000),(306987/500000)), ((370523/1000000),(678587/1000000)), ((146783/500000),(325673/500000)), ((57857/62500),1), ((48221/250000),(454439/1000000)), ((226857/1000000),(91723/250000)), ((970843/1000000),1)]
def cutGroup3 : List Cut := [⟨13,5,false,(214211/250000)⟩, ⟨13,12,false,(91723/250000)⟩, ⟨13,13,true,(970843/1000000)⟩, ⟨14,3,true,(299393/500000)⟩, ⟨15,7,false,(306987/500000)⟩, ⟨16,6,true,(126817/1000000)⟩, ⟨17,6,false,(36137/100000)⟩, ⟨18,6,false,(71509/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(36499/200000)), ((19717/50000),(548249/1000000)), ((768709/1000000),(431979/500000)), ((299393/500000),(220/251)), ((36823/50000),(220/251)), ((163501/200000),(214211/250000)), ((126817/1000000),(140707/500000)), ((356427/1000000),(31939/62500)), ((102639/250000),(678587/1000000)), ((358371/1000000),(306819/500000)), ((57857/62500),1), ((48221/250000),(454439/1000000)), ((226857/1000000),(91723/250000)), ((970843/1000000),1)]
def cutGroup4 : List Cut := [⟨18,7,false,(31939/62500)⟩, ⟨19,9,true,(302997/1000000)⟩, ⟨20,8,true,(102639/250000)⟩, ⟨21,9,true,(163337/500000)⟩, ⟨22,9,true,(358371/1000000)⟩, ⟨23,9,false,(306819/500000)⟩, ⟨24,6,false,(140707/500000)⟩, ⟨24,7,true,(356427/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(36499/200000)), ((18531/40000),(548249/1000000)), ((768709/1000000),(431979/500000)), ((299393/500000),(220/251)), ((36823/50000),(220/251)), ((163501/200000),(214211/250000)), ((81013/500000),(211653/1000000)), ((356427/1000000),(433987/1000000)), ((14401/31250),(74103/125000)), ((358371/1000000),(280217/500000)), ((57857/62500),1), ((48221/250000),(454439/1000000)), ((226857/1000000),(91723/250000)), ((970843/1000000),1)]
def cutGroup5 : List Cut := [⟨25,9,false,(280217/500000)⟩, ⟨26,6,true,(81013/500000)⟩, ⟨27,8,false,(639209/1000000)⟩, ⟨28,1,true,(18531/40000)⟩, ⟨28,6,false,(211653/1000000)⟩, ⟨28,7,false,(433987/1000000)⟩, ⟨29,8,false,(74103/125000)⟩, ⟨30,8,true,(14401/31250)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨31,3,false,(214211/250000)⟩, ⟨32,4,false,(431979/500000)⟩, ⟨33,3,true,(173273/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor34.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor34 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hCQS hHQR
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
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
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
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  exact coordinate_false p hbox hs hstate91


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRpmppp.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppppmp
