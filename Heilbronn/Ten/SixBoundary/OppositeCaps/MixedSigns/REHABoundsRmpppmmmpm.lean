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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRmpppmmmp

/-! The scalar contradiction of the HA/RE route BoundsRmpppmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpppmmmpm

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

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-31505729237/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((26194908309/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((20787435979/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((12700070801/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-28106192607/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((13897894329/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((130022863973/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-15943657/2500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((1426071879/44000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-774138307/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    have hp : InTriangle (W 6) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) false
    exact h
  let tb19 := (Bracket.fact (0,4,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨158, false, (206056763/250000000)⟩, ⟨149, false, (14437485709/27500000000)⟩, ⟨148, false, (749211/1000000)⟩, ⟨145, false, (2242305659/4000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (13183458011/25000000000)⟩, ⟨134, false, (174583/200000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨129, false, (1245947086259/2200000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨89, false, (109537/125000)⟩, ⟨18, false, (749211/1000000)⟩, ⟨58, false, (109537/125000)⟩, ⟨14, false, (749211/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (5249721477/8000000000)⟩, ⟨35, false, (7007/8000)⟩, ⟨34, false, (6634847503/8000000000)⟩, ⟨29, false, (2974500853189/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (19517933751/200000000000)⟩, ⟨145, true, (25417/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2191732977/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1757694341/4000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (35925589107/125000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (5949752767/12500000000)⟩, ⟨34, true, (70957701353/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (206056763/250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((206056763/250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (14437485709/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((14437485709/27500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (749211/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((749211/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (2242305659/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((2242305659/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (13183458011/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((13183458011/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (174583/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((174583/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (2808267023/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((2808267023/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (1245947086259/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((1245947086259/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (416598493/500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((416598493/500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (104836305441/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((104836305441/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (174583/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((174583/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (524971081/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((524971081/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (109537/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((109537/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (749211/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((749211/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (109537/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((109537/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (749211/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((749211/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,1) true (5249721477/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((5249721477/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (7007/8000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((7007/8000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (6634847503/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((6634847503/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (2974500853189/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((2974500853189/5500000000000))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (19517933751/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-19517933751/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (25417/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-25417/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (2191732977/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-2191732977/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (1757694341/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-1757694341/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (35925589107/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-35925589107/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (5949752767/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-5949752767/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (70957701353/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-70957701353/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(1,[256, 89]), (-1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (-1,[47, 235]), (1,[27, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := earSupportTerms (2,1,9,5,4) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 1 6 0 5 8 9
def clause : Clause := [[(-1,[58, 169]), (-1,[589, 16]), (1,[89, 156]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(-1,[234, 126]), (-1,[123, 246]), (1,[236, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (2,6,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 1 9 5 4 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,1,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,6,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [72, 69, 37], ⟨45, true, (283589/1000000)⟩⟩, ⟨.polynomial 1, [17, 70, 63], ⟨568, false, (86287/125000)⟩⟩, ⟨.polynomial 2, [82, 69, 80, 76, 22], ⟨28, true, (6457/62500)⟩⟩, ⟨.polynomial 3, [79, 72, 78, 75, 21], ⟨36, true, (102409/1000000)⟩⟩, ⟨.polynomial 4, [76, 71, 74, 73, 22], ⟨68, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [65, 59, 64, 62, 14], ⟨234, true, (27151/250000)⟩⟩, ⟨.polynomial 6, [66, 48, 65, 50, 10], ⟨235, true, (85947/500000)⟩⟩, ⟨.polynomial 7, [80, 62, 78, 64, 31], ⟨147, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨147, true, (131143/1000000)⟩, ⟨235, true, (85947/500000)⟩, ⟨234, true, (27151/250000)⟩, ⟨68, true, (131143/1000000)⟩, ⟨36, true, (102409/1000000)⟩, ⟨28, true, (6457/62500)⟩, ⟨568, false, (86287/125000)⟩, ⟨45, true, (283589/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 37, 52, 42, 11], ⟨359, true, (3719/31250)⟩⟩, ⟨.polynomial 9, [53, 36, 52, 39, 14], ⟨157, true, (126509/1000000)⟩⟩, ⟨.polynomial 10, [67, 51, 61, 57, 23], ⟨146, true, (160631/1000000)⟩⟩, ⟨.polynomial 11, [63, 52, 62, 55, 24], ⟨156, true, (51427/500000)⟩⟩, ⟨.polynomial 12, [9, 54, 79, 71, 22], ⟨38, true, (111323/1000000)⟩⟩, ⟨.polynomial 13, [80, 38, 8, 40, 11], ⟨78, true, (111167/1000000)⟩⟩, ⟨.polynomial 14, [67, 43, 64, 48, 15], ⟨259, true, (19769/200000)⟩⟩, ⟨.polynomial 15, [75, 87, 56, 94, 66, 91, 32], ⟨236, true, (6531/62500)⟩⟩]
def state1 : List Endpoint := [⟨236, true, (6531/62500)⟩, ⟨259, true, (19769/200000)⟩, ⟨78, true, (111167/1000000)⟩, ⟨38, true, (111323/1000000)⟩, ⟨156, true, (51427/500000)⟩, ⟨146, true, (160631/1000000)⟩, ⟨157, true, (126509/1000000)⟩, ⟨359, true, (3719/31250)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [44, 13, 65, 83, 1, 11, 30], ⟨256, true, (9941/100000)⟩⟩, ⟨.polynomial 17, [61, 73, 5, 11, 58, 75, 28], ⟨356, true, (5707/31250)⟩⟩, ⟨.polynomial 18, [62, 73, 8, 12, 61, 75, 30], ⟨137, true, (43133/250000)⟩⟩, ⟨.polynomial 19, [98, 62, 74, 94, 90, 12, 26], ⟨27, true, (76737/500000)⟩⟩, ⟨.polynomial 20, [76, 63, 53, 13, 75, 2, 27], ⟨267, true, (104899/1000000)⟩⟩, ⟨.polynomial 21, [20, 62, 90, 68, 93, 65, 40], ⟨456, true, (164589/1000000)⟩⟩, ⟨.polynomial 22, [91, 3, 85, 66, 90, 63, 41], ⟨567, true, (25223/200000)⟩⟩, ⟨.polynomial 23, [17, 13, 80, 66, 83, 59, 29], ⟨257, true, (59701/500000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (59701/500000)⟩, ⟨567, true, (25223/200000)⟩, ⟨456, true, (164589/1000000)⟩, ⟨267, true, (104899/1000000)⟩, ⟨27, true, (76737/500000)⟩, ⟨137, true, (43133/250000)⟩, ⟨356, true, (5707/31250)⟩, ⟨256, true, (9941/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [66, 89, 91, 65, 11, 12, 44], ⟨168, true, (23277/200000)⟩⟩, ⟨.polynomial 25, [100, 50, 67, 88, 12, 2, 41], ⟨367, true, (48073/500000)⟩⟩, ⟨.polynomial 26, [20, 52, 83, 66, 86, 57, 32], ⟨278, true, (115233/1000000)⟩⟩, ⟨.polynomial 27, [7, 98, 82], ⟨24, true, (169737/500000)⟩⟩, ⟨.polynomial 28, [105, 97, 11], ⟨25, true, (28541/100000)⟩⟩, ⟨.polynomial 29, [25, 94, 70], ⟨13, true, (288409/1000000)⟩⟩, ⟨.polynomial 30, [102, 99, 8], ⟨45, true, (350589/1000000)⟩⟩, ⟨.polynomial 31, [103, 96, 20], ⟨14, true, (346631/1000000)⟩⟩]
def state3 : List Endpoint := [⟨14, true, (346631/1000000)⟩, ⟨45, true, (350589/1000000)⟩, ⟨13, true, (288409/1000000)⟩, ⟨25, true, (28541/100000)⟩, ⟨24, true, (169737/500000)⟩, ⟨278, true, (115233/1000000)⟩, ⟨367, true, (48073/500000)⟩, ⟨168, true, (23277/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [103, 18, 63], ⟨48, true, (297167/1000000)⟩⟩, ⟨.polynomial 33, [102, 96, 10], ⟨57, true, (62423/200000)⟩⟩, ⟨.polynomial 34, [18, 85, 75], ⟨123, true, (4539/15625)⟩⟩, ⟨.polynomial 35, [46, 86, 24], ⟨246, false, (154821/250000)⟩⟩, ⟨.polynomial 36, [47, 91, 28], ⟨127, false, (162193/250000)⟩⟩, ⟨.polynomial 37, [92, 16, 70], ⟨246, true, (290899/1000000)⟩⟩, ⟨.polynomial 38, [21, 89, 26], ⟨125, true, (9227/31250)⟩⟩, ⟨.polynomial 39, [85, 13, 72], ⟨346, true, (141073/500000)⟩⟩]
def state4 : List Endpoint := [⟨346, true, (141073/500000)⟩, ⟨125, true, (9227/31250)⟩, ⟨246, true, (290899/1000000)⟩, ⟨127, false, (162193/250000)⟩, ⟨246, false, (154821/250000)⟩, ⟨123, true, (4539/15625)⟩, ⟨57, true, (62423/200000)⟩, ⟨48, true, (297167/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨346, true, (141073/500000)⟩, ⟨125, true, (9227/31250)⟩, ⟨246, true, (290899/1000000)⟩, ⟨127, false, (162193/250000)⟩, ⟨246, false, (154821/250000)⟩, ⟨123, true, (4539/15625)⟩, ⟨57, true, (62423/200000)⟩, ⟨48, true, (297167/1000000)⟩, ⟨14, true, (346631/1000000)⟩, ⟨45, true, (350589/1000000)⟩, ⟨13, true, (288409/1000000)⟩, ⟨25, true, (28541/100000)⟩, ⟨24, true, (169737/500000)⟩, ⟨278, true, (115233/1000000)⟩, ⟨168, true, (23277/200000)⟩, ⟨257, true, (59701/500000)⟩, ⟨27, true, (76737/500000)⟩, ⟨137, true, (43133/250000)⟩, ⟨256, true, (9941/100000)⟩, ⟨259, true, (19769/200000)⟩, ⟨38, true, (111323/1000000)⟩, ⟨146, true, (160631/1000000)⟩, ⟨359, true, (3719/31250)⟩, ⟨36, true, (102409/1000000)⟩, ⟨158, false, (206056763/250000000)⟩, ⟨149, false, (14437485709/27500000000)⟩, ⟨148, false, (749211/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (174583/200000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨129, false, (1245947086259/2200000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨89, false, (109537/125000)⟩, ⟨18, false, (749211/1000000)⟩, ⟨58, false, (109537/125000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (5249721477/8000000000)⟩, ⟨35, false, (7007/8000)⟩, ⟨34, false, (6634847503/8000000000)⟩, ⟨29, false, (2974500853189/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25417/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2191732977/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1757694341/4000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5949752767/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 20, 21, 23, 25, 27, 29, 31, 36, 40, 41, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 66, 67, 69, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 95, 97, 99, 101, 103, 104, 105, 106, 107, 109, 111, 112, 115, 117, 120] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [8, 39], ⟨15, true, (1763/15625)⟩⟩, ⟨.polynomial 41, [51, 5], ⟨248, true, (13763/125000)⟩⟩, ⟨.polynomial 42, [7, 5], ⟨237, true, (106267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,5, false⟩, [48, 71, 81, 19, 47, 42], ⟨57, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [49, 72, 82, 20, 24, 74, 65], ⟨378, true, (95469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [50, 73, 83, 21, 13, 74], ⟨147, true, (70129/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [51, 74, 84, 22, 81, 25, 58], ⟨579, true, (93787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [51, 25, 84, 88, 52, 41], ⟨246, false, (597/1000)⟩⟩]
def state5 : List Endpoint := [⟨246, false, (597/1000)⟩, ⟨579, true, (93787/1000000)⟩, ⟨147, true, (70129/500000)⟩, ⟨378, true, (95469/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨237, true, (106267/1000000)⟩, ⟨248, true, (13763/125000)⟩, ⟨15, true, (1763/15625)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [52, 26, 85, 89, 81, 74, 56], ⟨169, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [52, 74, 80, 90, 15, 24, 2], ⟨567, true, (27147/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [50, 67, 84, 33, 19, 74, 65], ⟨456, true, (18029/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [50, 0, 88, 90, 18, 87], ⟨68, true, (16699/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [51, 1, 89, 91, 54, 41], ⟨346, false, (170373/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [52, 2, 90, 92, 51, 66], ⟨568, false, (627543/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [10, 4, 86, 91, 34, 72, 9], ⟨368, true, (127663/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [52, 29, 3, 89, 97, 20, 85], ⟨236, true, (25643/200000)⟩⟩]
def state6 : List Endpoint := [⟨236, true, (25643/200000)⟩, ⟨368, true, (127663/1000000)⟩, ⟨568, false, (627543/1000000)⟩, ⟨346, false, (170373/250000)⟩, ⟨68, true, (16699/125000)⟩, ⟨456, true, (18029/100000)⟩, ⟨567, true, (27147/200000)⟩, ⟨169, true, (118069/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [51, 73, 83, 0, 17, 76], ⟨156, true, (3249/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [52, 74, 84, 1, 36, 39, 65], ⟨569, true, (48757/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [53, 75, 85, 2, 31, 13, 64], ⟨678, true, (193/2000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [53, 73, 34, 87, 89, 80, 77], ⟨378, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [50, 11, 85, 87, 17, 37, 76], ⟨367, true, (54413/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [50, 75, 80, 83, 103, 33, 32], ⟨27, true, (165671/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [51, 76, 81, 84, 6, 24, 40], ⟨267, true, (67943/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [52, 77, 82, 85, 80, 44, 6], ⟨167, true, (53007/500000)⟩⟩]
def state7 : List Endpoint := [⟨167, true, (53007/500000)⟩, ⟨267, true, (67943/500000)⟩, ⟨27, true, (165671/1000000)⟩, ⟨367, true, (54413/500000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨678, true, (193/2000)⟩, ⟨569, true, (48757/500000)⟩, ⟨156, true, (3249/31250)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [52, 18, 41, 86, 46, 76, 72], ⟨579, true, (48589/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [12, 76, 4, 87, 85, 80, 8], ⟨157, true, (15329/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [52, 72, 75, 20, 26, 83, 11], ⟨367, true, (122967/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [51, 73, 74, 1, 107, 37, 47], ⟨37, true, (172449/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [14, 9, 75, 18, 104, 16], ⟨78, true, (126517/1000000)⟩⟩, ⟨.polynomial 43, [98, 59], ⟨249, true, (77887/200000)⟩⟩, ⟨.polynomial 44, [99, 64], ⟨125, true, (322933/1000000)⟩⟩, ⟨.polynomial 45, [103, 12], ⟨58, true, (13927/20000)⟩⟩]
def state8 : List Endpoint := [⟨58, true, (13927/20000)⟩, ⟨125, true, (322933/1000000)⟩, ⟨249, true, (77887/200000)⟩, ⟨78, true, (126517/1000000)⟩, ⟨37, true, (172449/1000000)⟩, ⟨367, true, (122967/1000000)⟩, ⟨157, true, (15329/100000)⟩, ⟨579, true, (48589/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨58, true, (13927/20000)⟩, ⟨125, true, (322933/1000000)⟩, ⟨249, true, (77887/200000)⟩, ⟨78, true, (126517/1000000)⟩, ⟨37, true, (172449/1000000)⟩, ⟨367, true, (122967/1000000)⟩, ⟨157, true, (15329/100000)⟩, ⟨579, true, (48589/500000)⟩, ⟨167, true, (53007/500000)⟩, ⟨267, true, (67943/500000)⟩, ⟨27, true, (165671/1000000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨678, true, (193/2000)⟩, ⟨569, true, (48757/500000)⟩, ⟨236, true, (25643/200000)⟩, ⟨568, false, (627543/1000000)⟩, ⟨346, false, (170373/250000)⟩, ⟨456, true, (18029/100000)⟩, ⟨567, true, (27147/200000)⟩, ⟨169, true, (118069/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨147, true, (70129/500000)⟩, ⟨57, false, (597/1000)⟩, ⟨248, true, (13763/125000)⟩, ⟨15, true, (1763/15625)⟩, ⟨25, true, (28541/100000)⟩, ⟨38, true, (111323/1000000)⟩, ⟨359, true, (3719/31250)⟩, ⟨158, false, (206056763/250000000)⟩, ⟨149, false, (14437485709/27500000000)⟩, ⟨148, false, (749211/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (174583/200000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨129, false, (1245947086259/2200000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨89, false, (109537/125000)⟩, ⟨18, false, (749211/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (5249721477/8000000000)⟩, ⟨35, false, (7007/8000)⟩, ⟨29, false, (2974500853189/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25417/200000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2191732977/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1757694341/4000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5949752767/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 19, 21, 22, 23, 24, 26, 28, 30, 31, 43, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [52, 8], ⟨124, true, (88233/125000)⟩⟩, ⟨.polynomial 47, [11, 75, 67], ⟨24, true, (351671/1000000)⟩⟩, ⟨.polynomial 48, [6, 76, 63], ⟨34, true, (358449/1000000)⟩⟩, ⟨.polynomial 0, [78, 76, 20], ⟨45, true, (36629/100000)⟩⟩, ⟨.polynomial 49, [78, 7, 55], ⟨48, true, (312517/1000000)⟩⟩, ⟨.polynomial 50, [78, 74, 23], ⟨57, true, (64347/200000)⟩⟩, ⟨.polynomial 51, [77, 75, 14], ⟨17, true, (146007/500000)⟩⟩, ⟨.polynomial 52, [21, 72, 64], ⟨123, true, (62843/200000)⟩⟩]
def state9 : List Endpoint := [⟨123, true, (62843/200000)⟩, ⟨17, true, (146007/500000)⟩, ⟨57, true, (64347/200000)⟩, ⟨48, true, (312517/1000000)⟩, ⟨45, true, (36629/100000)⟩, ⟨34, true, (358449/1000000)⟩, ⟨24, true, (351671/1000000)⟩, ⟨124, true, (88233/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [74, 17, 60], ⟨246, true, (160943/500000)⟩⟩, ⟨.polynomial 54, [74, 73, 28], ⟨129, true, (304069/1000000)⟩⟩, ⟨.polynomial 55, [71, 15, 62], ⟨346, true, (308967/1000000)⟩⟩, ⟨.polynomial 56, [69, 22, 60], ⟨358, true, (304069/1000000)⟩⟩, ⟨.polynomial 57, [33, 63, 60], ⟨148, true, (163129/500000)⟩⟩, ⟨.polynomial 2, [91, 13, 38, 39, 57], ⟨28, true, (110213/1000000)⟩⟩, ⟨.polynomial 3, [11, 87, 90, 89, 56], ⟨36, true, (56233/500000)⟩⟩, ⟨.polynomial 4, [90, 15, 10, 88, 57], ⟨68, true, (135977/1000000)⟩⟩]
def state10 : List Endpoint := [⟨68, true, (135977/1000000)⟩, ⟨36, true, (56233/500000)⟩, ⟨28, true, (110213/1000000)⟩, ⟨148, true, (163129/500000)⟩, ⟨358, true, (304069/1000000)⟩, ⟨346, true, (308967/1000000)⟩, ⟨129, true, (304069/1000000)⟩, ⟨246, true, (160943/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [8, 39, 83, 15, 51], ⟨234, true, (120309/1000000)⟩⟩, ⟨.polynomial 6, [9, 5, 84, 76, 48], ⟨235, true, (197549/1000000)⟩⟩, ⟨.polynomial 58, [1, 5, 17, 78, 50], ⟨248, true, (15021/125000)⟩⟩, ⟨.polynomial 59, [19, 72, 91, 73, 61], ⟨589, true, (10639/100000)⟩⟩, ⟨.polynomial 60, [44, 0, 20, 70, 48], ⟨59, true, (18627/200000)⟩⟩, ⟨.polynomial 10, [20, 78, 86, 83, 60], ⟨146, true, (20289/125000)⟩⟩, ⟨.polynomial 11, [23, 79, 87, 81, 61], ⟨156, true, (10789/100000)⟩⟩, ⟨.polynomial 12, [9, 11, 23, 90, 59], ⟨38, true, (58587/500000)⟩⟩]
def state11 : List Endpoint := [⟨38, true, (58587/500000)⟩, ⟨156, true, (10789/100000)⟩, ⟨146, true, (20289/125000)⟩, ⟨59, true, (18627/200000)⟩, ⟨589, true, (10639/100000)⟩, ⟨248, true, (15021/125000)⟩, ⟨235, true, (197549/1000000)⟩, ⟨234, true, (120309/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 13, [24, 36, 8, 73, 39], ⟨78, true, (1988/15625)⟩⟩, ⟨.polynomial 14, [27, 75, 15, 78, 54], ⟨259, true, (122849/1000000)⟩⟩, ⟨.polynomial 16, [39, 12, 90, 26, 0, 10, 66], ⟨256, true, (105229/1000000)⟩⟩, ⟨.polynomial 19, [25, 85, 93, 103, 101, 9, 60], ⟨27, true, (33951/200000)⟩⟩, ⟨.polynomial 23, [11, 34, 27, 86, 20, 83, 60], ⟨257, true, (25961/200000)⟩⟩, ⟨.polynomial 24, [17, 100, 29, 86, 5, 6, 73], ⟨168, true, (120657/1000000)⟩⟩, ⟨.polynomial 61, [30, 49, 10, 101, 9, 0, 70], ⟨156, true, (58969/500000)⟩⟩, ⟨.polynomial 26, [14, 79, 30, 42, 23, 82, 63], ⟨278, true, (141767/1000000)⟩⟩]
def state12 : List Endpoint := [⟨278, true, (141767/1000000)⟩, ⟨156, true, (58969/500000)⟩, ⟨168, true, (120657/1000000)⟩, ⟨257, true, (25961/200000)⟩, ⟨27, true, (33951/200000)⟩, ⟨256, true, (105229/1000000)⟩, ⟨259, true, (122849/1000000)⟩, ⟨78, true, (1988/15625)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [4, 106, 98], ⟨24, true, (71151/200000)⟩⟩, ⟨.polynomial 28, [110, 106, 6], ⟨25, true, (291229/1000000)⟩⟩, ⟨.polynomial 29, [19, 105, 91], ⟨13, true, (149233/500000)⟩⟩, ⟨.polynomial 31, [110, 106, 13], ⟨14, true, (43539/125000)⟩⟩, ⟨.polynomial 32, [110, 11, 87], ⟨48, true, (19577/62500)⟩⟩, ⟨.polynomial 62, [30, 59], ⟨15, true, (121601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [85, 104, 112, 10, 2, 37], ⟨147, true, (35521/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [85, 12, 112, 116, 109, 29, 89], ⟨169, true, (15181/125000)⟩⟩]
def state13 : List Endpoint := [⟨169, true, (15181/125000)⟩, ⟨147, true, (35521/250000)⟩, ⟨15, true, (121601/1000000)⟩, ⟨48, true, (19577/62500)⟩, ⟨14, true, (43539/125000)⟩, ⟨13, true, (149233/500000)⟩, ⟨25, true, (291229/1000000)⟩, ⟨24, true, (71151/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨169, true, (15181/125000)⟩, ⟨147, true, (35521/250000)⟩, ⟨15, true, (121601/1000000)⟩, ⟨48, true, (19577/62500)⟩, ⟨13, true, (149233/500000)⟩, ⟨25, true, (291229/1000000)⟩, ⟨24, true, (71151/200000)⟩, ⟨278, true, (141767/1000000)⟩, ⟨156, true, (58969/500000)⟩, ⟨168, true, (120657/1000000)⟩, ⟨257, true, (25961/200000)⟩, ⟨256, true, (105229/1000000)⟩, ⟨259, true, (122849/1000000)⟩, ⟨38, true, (58587/500000)⟩, ⟨146, true, (20289/125000)⟩, ⟨59, true, (18627/200000)⟩, ⟨248, true, (15021/125000)⟩, ⟨234, true, (120309/1000000)⟩, ⟨36, true, (56233/500000)⟩, ⟨358, true, (304069/1000000)⟩, ⟨346, true, (308967/1000000)⟩, ⟨246, true, (160943/500000)⟩, ⟨123, true, (62843/200000)⟩, ⟨57, true, (64347/200000)⟩, ⟨45, true, (36629/100000)⟩, ⟨124, true, (88233/125000)⟩, ⟨58, true, (13927/20000)⟩, ⟨367, true, (122967/1000000)⟩, ⟨579, true, (48589/500000)⟩, ⟨267, true, (67943/500000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨568, false, (627543/1000000)⟩, ⟨346, false, (170373/250000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (3719/31250)⟩, ⟨158, false, (206056763/250000000)⟩, ⟨149, false, (14437485709/27500000000)⟩, ⟨148, false, (749211/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (174583/200000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨129, false, (1245947086259/2200000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨89, false, (109537/125000)⟩, ⟨18, false, (749211/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (5249721477/8000000000)⟩, ⟨35, false, (7007/8000)⟩, ⟨29, false, (2974500853189/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25417/200000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2191732977/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1757694341/4000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5949752767/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 21, 23, 25, 28, 29, 31, 32, 34, 36, 39, 40, 45, 47, 49, 51, 55, 56, 60, 62, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [53, 72, 76, 84, 23, 10, 28], ⟨567, true, (141403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [52, 66, 80, 19, 25, 72, 65], ⟨456, true, (36503/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [52, 0, 82, 84, 5, 28], ⟨68, true, (68037/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [37, 2, 80, 83, 16, 22, 33], ⟨368, true, (146427/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [53, 13, 1, 83, 89, 26, 79], ⟨236, true, (133177/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [52, 70, 78, 0, 17, 40, 63], ⟨569, true, (25229/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [53, 71, 79, 1, 13, 36, 62], ⟨678, true, (12933/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [53, 70, 17, 81, 82, 75, 26], ⟨378, true, (15181/125000)⟩⟩]
def state14 : List Endpoint := [⟨378, true, (15181/125000)⟩, ⟨678, true, (12933/125000)⟩, ⟨569, true, (25229/250000)⟩, ⟨236, true, (133177/1000000)⟩, ⟨368, true, (146427/1000000)⟩, ⟨68, true, (68037/500000)⟩, ⟨456, true, (36503/200000)⟩, ⟨567, true, (141403/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [41, 68, 37, 82, 20, 69, 2], ⟨579, true, (49441/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [50, 72, 75, 78, 4, 30, 20], ⟨267, true, (145731/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [51, 73, 76, 79, 75, 24, 18], ⟨167, true, (54303/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [43, 71, 38, 80, 78, 75, 19], ⟨157, true, (163313/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [50, 68, 71, 13, 32, 77, 8], ⟨367, true, (6497/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [49, 69, 70, 1, 96, 17, 26], ⟨37, true, (89057/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [45, 7, 71, 13, 40, 11], ⟨78, true, (67487/500000)⟩⟩, ⟨.polynomial 43, [40, 57], ⟨249, true, (99023/250000)⟩⟩]
def state15 : List Endpoint := [⟨249, true, (99023/250000)⟩, ⟨78, true, (67487/500000)⟩, ⟨37, true, (89057/500000)⟩, ⟨367, true, (6497/50000)⟩, ⟨157, true, (163313/1000000)⟩, ⟨167, true, (54303/500000)⟩, ⟨267, true, (145731/1000000)⟩, ⟨579, true, (49441/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [93, 9], ⟨58, true, (351657/500000)⟩⟩, ⟨.polynomial 46, [77, 6], ⟨124, true, (88557/125000)⟩⟩, ⟨.polynomial 48, [4, 99, 87], ⟨34, true, (182057/500000)⟩⟩, ⟨.polynomial 0, [101, 99, 17], ⟨45, true, (73703/200000)⟩⟩, ⟨.polynomial 49, [101, 5, 79], ⟨48, true, (160487/500000)⟩⟩, ⟨.polynomial 50, [101, 98, 20], ⟨57, true, (327403/1000000)⟩⟩, ⟨.polynomial 51, [101, 99, 11], ⟨17, true, (147303/500000)⟩⟩, ⟨.polynomial 52, [18, 96, 88], ⟨123, true, (319177/1000000)⟩⟩]
def state16 : List Endpoint := [⟨123, true, (319177/1000000)⟩, ⟨17, true, (147303/500000)⟩, ⟨57, true, (327403/1000000)⟩, ⟨48, true, (160487/500000)⟩, ⟨45, true, (73703/200000)⟩, ⟨34, true, (182057/500000)⟩, ⟨124, true, (88557/125000)⟩, ⟨58, true, (351657/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 53, [98, 14, 84], ⟨246, true, (331731/1000000)⟩⟩, ⟨.polynomial 54, [98, 97, 25], ⟨129, true, (38431/125000)⟩⟩, ⟨.polynomial 55, [95, 13, 86], ⟨346, true, (15797/50000)⟩⟩, ⟨.polynomial 56, [93, 19, 84], ⟨358, true, (38431/125000)⟩⟩, ⟨.polynomial 57, [29, 87, 84], ⟨148, true, (82021/250000)⟩⟩, ⟨.polynomial 2, [114, 12, 34, 42, 81], ⟨28, true, (113637/1000000)⟩⟩, ⟨.polynomial 3, [11, 110, 113, 112, 80], ⟨36, true, (11323/100000)⟩⟩, ⟨.polynomial 4, [113, 14, 10, 111, 81], ⟨68, true, (17257/125000)⟩⟩]
def state17 : List Endpoint := [⟨68, true, (17257/125000)⟩, ⟨36, true, (11323/100000)⟩, ⟨28, true, (113637/1000000)⟩, ⟨148, true, (82021/250000)⟩, ⟨358, true, (38431/125000)⟩, ⟨346, true, (15797/50000)⟩, ⟨129, true, (38431/125000)⟩, ⟨246, true, (331731/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨68, true, (17257/125000)⟩, ⟨36, true, (11323/100000)⟩, ⟨28, true, (113637/1000000)⟩, ⟨148, true, (82021/250000)⟩, ⟨358, true, (38431/125000)⟩, ⟨346, true, (15797/50000)⟩, ⟨129, true, (38431/125000)⟩, ⟨246, true, (331731/1000000)⟩, ⟨123, true, (319177/1000000)⟩, ⟨17, true, (147303/500000)⟩, ⟨57, true, (327403/1000000)⟩, ⟨45, true, (73703/200000)⟩, ⟨124, true, (88557/125000)⟩, ⟨58, true, (351657/500000)⟩, ⟨249, true, (99023/250000)⟩, ⟨367, true, (6497/50000)⟩, ⟨157, true, (163313/1000000)⟩, ⟨267, true, (145731/1000000)⟩, ⟨579, true, (49441/500000)⟩, ⟨378, true, (15181/125000)⟩, ⟨678, true, (12933/125000)⟩, ⟨169, true, (15181/125000)⟩, ⟨15, true, (121601/1000000)⟩, ⟨24, true, (71151/200000)⟩, ⟨156, true, (58969/500000)⟩, ⟨59, true, (18627/200000)⟩, ⟨248, true, (15021/125000)⟩, ⟨234, true, (120309/1000000)⟩, ⟨568, false, (627543/1000000)⟩, ⟨346, false, (170373/250000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (3719/31250)⟩, ⟨158, false, (206056763/250000000)⟩, ⟨149, false, (14437485709/27500000000)⟩, ⟨148, false, (749211/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (174583/200000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨129, false, (1245947086259/2200000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨89, false, (109537/125000)⟩, ⟨18, false, (749211/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (5249721477/8000000000)⟩, ⟨35, false, (7007/8000)⟩, ⟨29, false, (2974500853189/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25417/200000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2191732977/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1757694341/4000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5949752767/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 19, 20, 22, 23, 24, 25, 32, 34, 38, 40, 47, 48, 49, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 63, [27, 70, 8, 7, 42], ⟨236, true, (134113/1000000)⟩⟩, ⟨.polynomial 5, [9, 27, 73, 13, 41], ⟨234, true, (125109/1000000)⟩⟩, ⟨.polynomial 6, [10, 6, 74, 66, 38], ⟨235, true, (201299/1000000)⟩⟩, ⟨.polynomial 58, [1, 6, 15, 68, 40], ⟨248, true, (49/400)⟩⟩, ⟨.polynomial 59, [17, 62, 29, 63, 51], ⟨589, true, (107347/1000000)⟩⟩, ⟨.polynomial 60, [27, 0, 18, 60, 38], ⟨59, true, (47597/500000)⟩⟩, ⟨.polynomial 10, [18, 68, 76, 73, 50], ⟨146, true, (162679/1000000)⟩⟩, ⟨.polynomial 12, [9, 11, 20, 79, 48], ⟨38, true, (23929/200000)⟩⟩]
def state18 : List Endpoint := [⟨38, true, (23929/200000)⟩, ⟨146, true, (162679/1000000)⟩, ⟨59, true, (47597/500000)⟩, ⟨589, true, (107347/1000000)⟩, ⟨248, true, (49/400)⟩, ⟨235, true, (201299/1000000)⟩, ⟨234, true, (125109/1000000)⟩, ⟨236, true, (134113/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 13, [21, 28, 8, 62, 36], ⟨78, true, (27283/200000)⟩⟩, ⟨.polynomial 14, [23, 64, 15, 67, 43], ⟨259, true, (124627/1000000)⟩⟩, ⟨.polynomial 19, [33, 73, 81, 90, 88, 7, 48], ⟨27, true, (42763/250000)⟩⟩, ⟨.polynomial 23, [9, 27, 23, 74, 19, 71, 48], ⟨257, true, (13289/100000)⟩⟩, ⟨.polynomial 24, [16, 88, 25, 74, 4, 36, 61], ⟨168, true, (15429/125000)⟩⟩, ⟨.polynomial 61, [26, 34, 8, 89, 7, 0, 58], ⟨156, true, (4891/40000)⟩⟩, ⟨.polynomial 26, [12, 67, 26, 33, 22, 70, 51], ⟨278, true, (1459/10000)⟩⟩, ⟨.polynomial 27, [4, 93, 86], ⟨24, true, (89263/250000)⟩⟩]
def state19 : List Endpoint := [⟨24, true, (89263/250000)⟩, ⟨278, true, (1459/10000)⟩, ⟨156, true, (4891/40000)⟩, ⟨168, true, (15429/125000)⟩, ⟨257, true, (13289/100000)⟩, ⟨27, true, (42763/250000)⟩, ⟨259, true, (124627/1000000)⟩, ⟨78, true, (27283/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 29, [17, 92, 78], ⟨13, true, (29923/100000)⟩⟩, ⟨.polynomial 31, [96, 93, 10], ⟨14, true, (348679/1000000)⟩⟩, ⟨.polynomial 32, [96, 9, 74], ⟨48, true, (64483/200000)⟩⟩, ⟨.polynomial 34, [18, 89, 81], ⟨123, true, (320113/1000000)⟩⟩, ⟨.polynomial 62, [29, 51], ⟨15, true, (3067/25000)⟩⟩, ⟨.polynomial 64, [28, 64], ⟨256, true, (53991/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [74, 93, 100, 11, 4, 34], ⟨147, true, (142483/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [74, 1, 100, 104, 98, 29, 78], ⟨169, true, (121903/1000000)⟩⟩]
def state20 : List Endpoint := [⟨169, true, (121903/1000000)⟩, ⟨147, true, (142483/1000000)⟩, ⟨256, true, (53991/500000)⟩, ⟨15, true, (3067/25000)⟩, ⟨123, true, (320113/1000000)⟩, ⟨48, true, (64483/200000)⟩, ⟨14, true, (348679/1000000)⟩, ⟨13, true, (29923/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [74, 93, 97, 105, 34, 12, 42], ⟨567, true, (72013/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [73, 87, 101, 26, 36, 93, 86], ⟨456, true, (18283/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [73, 0, 103, 105, 7, 39], ⟨68, true, (553/4000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [58, 2, 101, 104, 19, 31, 46], ⟨368, true, (149181/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [74, 15, 1, 104, 110, 8, 100], ⟨236, true, (33727/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [73, 91, 99, 0, 19, 61, 84], ⟨569, true, (6323/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [74, 92, 100, 1, 15, 49, 83], ⟨678, true, (6533/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [74, 91, 19, 102, 103, 96, 35], ⟨378, true, (121903/1000000)⟩⟩]
def state21 : List Endpoint := [⟨378, true, (121903/1000000)⟩, ⟨678, true, (6533/62500)⟩, ⟨569, true, (6323/62500)⟩, ⟨236, true, (33727/250000)⟩, ⟨368, true, (149181/1000000)⟩, ⟨68, true, (553/4000)⟩, ⟨456, true, (18283/100000)⟩, ⟨567, true, (72013/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨378, true, (121903/1000000)⟩, ⟨678, true, (6533/62500)⟩, ⟨569, true, (6323/62500)⟩, ⟨368, true, (149181/1000000)⟩, ⟨68, true, (553/4000)⟩, ⟨456, true, (18283/100000)⟩, ⟨567, true, (72013/500000)⟩, ⟨169, true, (121903/1000000)⟩, ⟨147, true, (142483/1000000)⟩, ⟨256, true, (53991/500000)⟩, ⟨15, true, (3067/25000)⟩, ⟨123, true, (320113/1000000)⟩, ⟨13, true, (29923/100000)⟩, ⟨24, true, (89263/250000)⟩, ⟨156, true, (4891/40000)⟩, ⟨259, true, (124627/1000000)⟩, ⟨38, true, (23929/200000)⟩, ⟨146, true, (162679/1000000)⟩, ⟨59, true, (47597/500000)⟩, ⟨248, true, (49/400)⟩, ⟨234, true, (125109/1000000)⟩, ⟨346, true, (15797/50000)⟩, ⟨246, true, (331731/1000000)⟩, ⟨124, true, (88557/125000)⟩, ⟨58, true, (351657/500000)⟩, ⟨367, true, (6497/50000)⟩, ⟨267, true, (145731/1000000)⟩, ⟨568, false, (627543/1000000)⟩, ⟨346, false, (170373/250000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (3719/31250)⟩, ⟨158, false, (206056763/250000000)⟩, ⟨149, false, (14437485709/27500000000)⟩, ⟨148, false, (749211/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (174583/200000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨129, false, (1245947086259/2200000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨89, false, (109537/125000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (5249721477/8000000000)⟩, ⟨35, false, (7007/8000)⟩, ⟨29, false, (2974500853189/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25417/200000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2191732977/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1757694341/4000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5949752767/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 22, 24, 25, 26, 28, 30, 37, 39, 44, 45, 47, 49, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [41, 17, 68, 22, 20, 11], ⟨236, true, (6749/50000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [30, 56, 27, 70, 16, 57, 3], ⟨579, true, (99199/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [39, 60, 63, 66, 1, 24, 11], ⟨267, true, (149501/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [40, 61, 64, 67, 63, 20, 17], ⟨167, true, (21877/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [32, 59, 29, 68, 66, 63, 18], ⟨157, true, (41581/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [39, 56, 59, 13, 26, 65, 8], ⟨367, true, (65679/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [38, 57, 58, 1, 84, 18, 22], ⟨37, true, (90057/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [34, 8, 59, 13, 31, 11], ⟨78, true, (137637/1000000)⟩⟩]
def state22 : List Endpoint := [⟨78, true, (137637/1000000)⟩, ⟨37, true, (90057/500000)⟩, ⟨367, true, (65679/500000)⟩, ⟨157, true, (41581/250000)⟩, ⟨167, true, (21877/200000)⟩, ⟨267, true, (149501/1000000)⟩, ⟨579, true, (99199/1000000)⟩, ⟨236, true, (6749/50000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 43, [31, 46], ⟨249, true, (397547/1000000)⟩⟩, ⟨.polynomial 45, [81, 10], ⟨58, true, (352189/500000)⟩⟩, ⟨.polynomial 46, [65, 6], ⟨124, true, (141847/200000)⟩⟩, ⟨.polynomial 65, [90, 86, 20], ⟨25, true, (146991/500000)⟩⟩, ⟨.polynomial 48, [5, 88, 76], ⟨34, true, (183057/500000)⟩⟩, ⟨.polynomial 0, [90, 88, 18], ⟨45, true, (36883/100000)⟩⟩, ⟨.polynomial 49, [90, 6, 68], ⟨48, true, (323637/1000000)⟩⟩, ⟨.polynomial 50, [90, 87, 21], ⟨57, true, (165013/500000)⟩⟩]
def state23 : List Endpoint := [⟨57, true, (165013/500000)⟩, ⟨48, true, (323637/1000000)⟩, ⟨45, true, (36883/100000)⟩, ⟨34, true, (183057/500000)⟩, ⟨25, true, (146991/500000)⟩, ⟨124, true, (141847/200000)⟩, ⟨58, true, (352189/500000)⟩, ⟨249, true, (397547/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 51, [90, 88, 12], ⟨17, true, (59077/200000)⟩⟩, ⟨.polynomial 52, [16, 85, 77], ⟨123, true, (16049/50000)⟩⟩, ⟨.polynomial 53, [87, 15, 73], ⟨246, true, (335501/1000000)⟩⟩, ⟨.polynomial 54, [87, 86, 26], ⟨129, true, (307903/1000000)⟩⟩, ⟨.polynomial 55, [84, 14, 75], ⟨346, true, (158679/500000)⟩⟩, ⟨.polynomial 56, [82, 21, 73], ⟨358, true, (307903/1000000)⟩⟩, ⟨.polynomial 57, [30, 76, 73], ⟨148, true, (328483/1000000)⟩⟩, ⟨.polynomial 2, [103, 13, 11, 39, 70], ⟨28, true, (28737/250000)⟩⟩]
def state24 : List Endpoint := [⟨28, true, (28737/250000)⟩, ⟨148, true, (328483/1000000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨346, true, (158679/500000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨246, true, (335501/1000000)⟩, ⟨123, true, (16049/50000)⟩, ⟨17, true, (59077/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 3, [11, 99, 102, 101, 69], ⟨36, true, (113499/1000000)⟩⟩, ⟨.polynomial 4, [102, 15, 10, 100, 70], ⟨68, true, (69279/500000)⟩⟩, ⟨.polynomial 63, [46, 94, 8, 7, 67], ⟨236, true, (17087/125000)⟩⟩, ⟨.polynomial 5, [9, 46, 97, 16, 66], ⟨234, true, (25271/200000)⟩⟩, ⟨.polynomial 6, [10, 6, 98, 90, 63], ⟨235, true, (101157/500000)⟩⟩, ⟨.polynomial 58, [1, 6, 18, 92, 65], ⟨248, true, (123109/1000000)⟩⟩, ⟨.polynomial 59, [20, 86, 48, 87, 75], ⟨589, true, (13471/125000)⟩⟩, ⟨.polynomial 60, [41, 0, 21, 84, 63], ⟨59, true, (95517/1000000)⟩⟩]
def state25 : List Endpoint := [⟨59, true, (95517/1000000)⟩, ⟨589, true, (13471/125000)⟩, ⟨248, true, (123109/1000000)⟩, ⟨235, true, (101157/500000)⟩, ⟨234, true, (25271/200000)⟩, ⟨236, true, (17087/125000)⟩, ⟨68, true, (69279/500000)⟩, ⟨36, true, (113499/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 10, [21, 92, 100, 97, 75], ⟨146, true, (16279/100000)⟩⟩, ⟨.polynomial 12, [9, 11, 23, 103, 73], ⟨38, true, (60153/500000)⟩⟩, ⟨.polynomial 13, [24, 35, 8, 86, 61], ⟨78, true, (6893/50000)⟩⟩, ⟨.polynomial 14, [26, 88, 15, 91, 68], ⟨259, true, (24993/200000)⟩⟩, ⟨.polynomial 19, [49, 97, 105, 114, 112, 7, 73], ⟨27, true, (34287/200000)⟩⟩, ⟨.polynomial 23, [9, 32, 26, 98, 19, 95, 73], ⟨257, true, (66917/500000)⟩⟩, ⟨.polynomial 24, [16, 112, 28, 98, 4, 52, 85], ⟨168, true, (62139/500000)⟩⟩, ⟨.polynomial 61, [29, 46, 8, 113, 7, 0, 83], ⟨156, true, (12297/100000)⟩⟩]
def state26 : List Endpoint := [⟨156, true, (12297/100000)⟩, ⟨168, true, (62139/500000)⟩, ⟨257, true, (66917/500000)⟩, ⟨27, true, (34287/200000)⟩, ⟨259, true, (24993/200000)⟩, ⟨78, true, (6893/50000)⟩, ⟨38, true, (60153/500000)⟩, ⟨146, true, (16279/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨156, true, (12297/100000)⟩, ⟨257, true, (66917/500000)⟩, ⟨27, true, (34287/200000)⟩, ⟨259, true, (24993/200000)⟩, ⟨78, true, (6893/50000)⟩, ⟨38, true, (60153/500000)⟩, ⟨146, true, (16279/100000)⟩, ⟨59, true, (95517/1000000)⟩, ⟨248, true, (123109/1000000)⟩, ⟨234, true, (25271/200000)⟩, ⟨236, true, (17087/125000)⟩, ⟨36, true, (113499/1000000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨346, true, (158679/500000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨246, true, (335501/1000000)⟩, ⟨123, true, (16049/50000)⟩, ⟨17, true, (59077/200000)⟩, ⟨57, true, (165013/500000)⟩, ⟨45, true, (36883/100000)⟩, ⟨124, true, (141847/200000)⟩, ⟨58, true, (352189/500000)⟩, ⟨367, true, (65679/500000)⟩, ⟨267, true, (149501/1000000)⟩, ⟨579, true, (99199/1000000)⟩, ⟨378, true, (121903/1000000)⟩, ⟨568, false, (627543/1000000)⟩, ⟨346, false, (170373/250000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (3719/31250)⟩, ⟨158, false, (206056763/250000000)⟩, ⟨149, false, (14437485709/27500000000)⟩, ⟨148, false, (749211/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (174583/200000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨129, false, (1245947086259/2200000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨89, false, (109537/125000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (5249721477/8000000000)⟩, ⟨35, false, (7007/8000)⟩, ⟨29, false, (2974500853189/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25417/200000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2191732977/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1757694341/4000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5949752767/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 18, 19, 20, 21, 22, 23, 24, 26, 29, 30, 34, 37, 38, 40, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 26, [9, 50, 20, 25, 16, 53, 35], ⟨278, true, (146703/1000000)⟩⟩, ⟨.polynomial 27, [3, 76, 69], ⟨24, true, (71487/200000)⟩⟩, ⟨.polynomial 29, [13, 75, 61], ⟨13, true, (299499/1000000)⟩⟩, ⟨.polynomial 31, [79, 76, 9], ⟨14, true, (34879/100000)⟩⟩, ⟨.polynomial 32, [79, 8, 57], ⟨48, true, (16193/50000)⟩⟩, ⟨.polynomial 34, [15, 72, 64], ⟨123, true, (40337/125000)⟩⟩, ⟨.polynomial 62, [23, 35], ⟨15, true, (30751/250000)⟩⟩, ⟨.polynomial 64, [22, 48], ⟨256, true, (10921/100000)⟩⟩]
def state27 : List Endpoint := [⟨256, true, (10921/100000)⟩, ⟨15, true, (30751/250000)⟩, ⟨123, true, (40337/125000)⟩, ⟨48, true, (16193/50000)⟩, ⟨14, true, (34879/100000)⟩, ⟨13, true, (299499/1000000)⟩, ⟨24, true, (71487/200000)⟩, ⟨278, true, (146703/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [57, 76, 83, 10, 4, 28], ⟨147, true, (142603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [57, 1, 83, 87, 81, 23, 61], ⟨169, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [57, 76, 80, 88, 28, 11, 34], ⟨567, true, (9053/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [56, 70, 84, 22, 30, 76, 69], ⟨456, true, (1463/8000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [56, 0, 86, 88, 7, 33], ⟨68, true, (34647/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [42, 2, 84, 87, 18, 25, 38], ⟨368, true, (74889/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [56, 73, 81, 24, 17, 44, 66], ⟨569, true, (3163/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [57, 74, 82, 25, 14, 40, 65], ⟨678, true, (104707/1000000)⟩⟩]
def state28 : List Endpoint := [⟨678, true, (104707/1000000)⟩, ⟨569, true, (3163/31250)⟩, ⟨368, true, (74889/500000)⟩, ⟨68, true, (34647/250000)⟩, ⟨456, true, (1463/8000)⟩, ⟨567, true, (9053/62500)⟩, ⟨169, true, (24393/200000)⟩, ⟨147, true, (142603/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [57, 73, 17, 84, 85, 78, 28], ⟨378, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [57, 23, 84, 32, 26, 11], ⟨236, true, (8593/62500)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [46, 72, 41, 86, 21, 73, 3], ⟨579, true, (99259/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [55, 76, 79, 82, 1, 34, 11], ⟨267, true, (75681/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [56, 77, 80, 83, 79, 26, 20], ⟨167, true, (54759/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [48, 75, 43, 84, 82, 79, 21], ⟨157, true, (166801/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [55, 72, 75, 13, 35, 81, 8], ⟨367, true, (16457/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [54, 73, 74, 1, 100, 20, 28], ⟨37, true, (11291/62500)⟩⟩]
def state29 : List Endpoint := [⟨37, true, (11291/62500)⟩, ⟨367, true, (16457/125000)⟩, ⟨157, true, (166801/1000000)⟩, ⟨167, true, (54759/500000)⟩, ⟨267, true, (75681/500000)⟩, ⟨579, true, (99259/1000000)⟩, ⟨236, true, (8593/62500)⟩, ⟨378, true, (24393/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [50, 8, 75, 13, 45, 11], ⟨78, true, (27613/200000)⟩⟩, ⟨.polynomial 43, [45, 62], ⟨249, true, (12437/31250)⟩⟩, ⟨.polynomial 45, [97, 10], ⟨58, true, (704557/1000000)⟩⟩, ⟨.polynomial 46, [81, 6], ⟨124, true, (88671/125000)⟩⟩, ⟨.polynomial 65, [106, 102, 20], ⟨25, true, (29521/100000)⟩⟩, ⟨.polynomial 48, [5, 104, 92], ⟨34, true, (5729/15625)⟩⟩, ⟨.polynomial 0, [106, 104, 18], ⟨45, true, (2951/8000)⟩⟩, ⟨.polynomial 49, [106, 6, 84], ⟨48, true, (64813/200000)⟩⟩]
def state30 : List Endpoint := [⟨48, true, (64813/200000)⟩, ⟨45, true, (2951/8000)⟩, ⟨34, true, (5729/15625)⟩, ⟨25, true, (29521/100000)⟩, ⟨124, true, (88671/125000)⟩, ⟨58, true, (704557/1000000)⟩, ⟨249, true, (12437/31250)⟩, ⟨78, true, (27613/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨48, true, (64813/200000)⟩, ⟨45, true, (2951/8000)⟩, ⟨34, true, (5729/15625)⟩, ⟨25, true, (29521/100000)⟩, ⟨124, true, (88671/125000)⟩, ⟨58, true, (704557/1000000)⟩, ⟨249, true, (12437/31250)⟩, ⟨367, true, (16457/125000)⟩, ⟨157, true, (166801/1000000)⟩, ⟨167, true, (54759/500000)⟩, ⟨267, true, (75681/500000)⟩, ⟨579, true, (99259/1000000)⟩, ⟨236, true, (8593/62500)⟩, ⟨378, true, (24393/200000)⟩, ⟨678, true, (104707/1000000)⟩, ⟨567, true, (9053/62500)⟩, ⟨169, true, (24393/200000)⟩, ⟨147, true, (142603/1000000)⟩, ⟨15, true, (30751/250000)⟩, ⟨24, true, (71487/200000)⟩, ⟨156, true, (12297/100000)⟩, ⟨38, true, (60153/500000)⟩, ⟨59, true, (95517/1000000)⟩, ⟨248, true, (123109/1000000)⟩, ⟨234, true, (25271/200000)⟩, ⟨568, false, (627543/1000000)⟩, ⟨346, false, (170373/250000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (3719/31250)⟩, ⟨158, false, (206056763/250000000)⟩, ⟨149, false, (14437485709/27500000000)⟩, ⟨148, false, (749211/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (174583/200000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨129, false, (1245947086259/2200000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨89, false, (109537/125000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (5249721477/8000000000)⟩, ⟨35, false, (7007/8000)⟩, ⟨29, false, (2974500853189/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25417/200000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2191732977/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1757694341/4000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5949752767/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 23, 25, 30, 32, 37, 39, 40, 41, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 50, [73, 70, 15], ⟨57, true, (10339/31250)⟩⟩, ⟨.polynomial 51, [73, 71, 10], ⟨17, true, (147759/500000)⟩⟩, ⟨.polynomial 52, [14, 68, 60], ⟨123, true, (10109/31250)⟩⟩, ⟨.polynomial 53, [70, 13, 56], ⟨246, true, (168681/500000)⟩⟩, ⟨.polynomial 54, [70, 69, 20], ⟨129, true, (61593/200000)⟩⟩, ⟨.polynomial 55, [67, 12, 58], ⟨346, true, (39707/125000)⟩⟩, ⟨.polynomial 56, [65, 19, 56], ⟨358, true, (61593/200000)⟩⟩, ⟨.polynomial 57, [24, 59, 56], ⟨148, true, (328603/1000000)⟩⟩]
def state31 : List Endpoint := [⟨148, true, (328603/1000000)⟩, ⟨358, true, (61593/200000)⟩, ⟨346, true, (39707/125000)⟩, ⟨129, true, (61593/200000)⟩, ⟨246, true, (168681/500000)⟩, ⟨123, true, (10109/31250)⟩, ⟨17, true, (147759/500000)⟩, ⟨57, true, (10339/31250)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 2, [86, 13, 11, 29, 53], ⟨28, true, (57679/500000)⟩⟩, ⟨.polynomial 3, [11, 82, 85, 84, 52], ⟨36, true, (28393/250000)⟩⟩, ⟨.polynomial 4, [85, 15, 10, 83, 53], ⟨68, true, (1733/12500)⟩⟩, ⟨.polynomial 63, [35, 77, 8, 7, 50], ⟨236, true, (69241/500000)⟩⟩, ⟨.polynomial 5, [9, 35, 80, 16, 49], ⟨234, true, (5079/40000)⟩⟩, ⟨.polynomial 6, [10, 6, 81, 73, 46], ⟨235, true, (101731/500000)⟩⟩, ⟨.polynomial 58, [1, 6, 18, 75, 48], ⟨248, true, (61687/500000)⟩⟩, ⟨.polynomial 59, [20, 69, 37, 70, 58], ⟨589, true, (26959/250000)⟩⟩]
def state32 : List Endpoint := [⟨589, true, (26959/250000)⟩, ⟨248, true, (61687/500000)⟩, ⟨235, true, (101731/500000)⟩, ⟨234, true, (5079/40000)⟩, ⟨236, true, (69241/500000)⟩, ⟨68, true, (1733/12500)⟩, ⟨36, true, (28393/250000)⟩, ⟨28, true, (57679/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 60, [34, 0, 21, 67, 46], ⟨59, true, (9559/100000)⟩⟩, ⟨.polynomial 10, [21, 75, 83, 80, 58], ⟨146, true, (162809/1000000)⟩⟩, ⟨.polynomial 12, [9, 11, 23, 86, 56], ⟨38, true, (24097/200000)⟩⟩, ⟨.polynomial 13, [24, 33, 8, 69, 44], ⟨78, true, (69051/500000)⟩⟩, ⟨.polynomial 14, [26, 71, 15, 74, 51], ⟨259, true, (125053/1000000)⟩⟩, ⟨.polynomial 19, [40, 80, 88, 97, 95, 7, 56], ⟨27, true, (21461/125000)⟩⟩, ⟨.polynomial 23, [9, 30, 26, 81, 19, 78, 56], ⟨257, true, (134303/1000000)⟩⟩, ⟨.polynomial 24, [16, 95, 28, 81, 4, 43, 68], ⟨168, true, (15553/125000)⟩⟩]
def state33 : List Endpoint := [⟨168, true, (15553/125000)⟩, ⟨257, true, (134303/1000000)⟩, ⟨27, true, (21461/125000)⟩, ⟨259, true, (125053/1000000)⟩, ⟨78, true, (69051/500000)⟩, ⟨38, true, (24097/200000)⟩, ⟨146, true, (162809/1000000)⟩, ⟨59, true, (9559/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 61, [29, 40, 8, 96, 7, 0, 66], ⟨156, true, (123079/1000000)⟩⟩, ⟨.polynomial 26, [12, 74, 29, 38, 22, 77, 59], ⟨278, true, (73553/500000)⟩⟩, ⟨.polynomial 27, [4, 100, 93], ⟨24, true, (44711/125000)⟩⟩, ⟨.polynomial 29, [17, 99, 85], ⟨13, true, (74893/250000)⟩⟩, ⟨.polynomial 31, [103, 100, 10], ⟨14, true, (348809/1000000)⟩⟩, ⟨.polynomial 32, [103, 9, 81], ⟨48, true, (162051/500000)⟩⟩, ⟨.polynomial 34, [18, 96, 88], ⟨123, true, (162241/500000)⟩⟩, ⟨.polynomial 62, [29, 59], ⟨15, true, (6153/50000)⟩⟩]
def state34 : List Endpoint := [⟨15, true, (6153/50000)⟩, ⟨123, true, (162241/500000)⟩, ⟨48, true, (162051/500000)⟩, ⟨14, true, (348809/1000000)⟩, ⟨13, true, (74893/250000)⟩, ⟨24, true, (44711/125000)⟩, ⟨278, true, (73553/500000)⟩, ⟨156, true, (123079/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 64, [28, 72], ⟨256, true, (21963/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [81, 100, 107, 11, 4, 37], ⟨147, true, (142623/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [81, 1, 107, 111, 105, 29, 85], ⟨169, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [81, 100, 104, 112, 34, 12, 46], ⟨567, true, (145109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [80, 94, 108, 26, 37, 100, 93], ⟨456, true, (182881/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [80, 0, 110, 112, 7, 42], ⟨68, true, (27729/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [66, 2, 108, 111, 19, 31, 51], ⟨368, true, (937/6250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [80, 97, 105, 27, 18, 68, 90], ⟨569, true, (25307/250000)⟩⟩]
def state35 : List Endpoint := [⟨569, true, (25307/250000)⟩, ⟨368, true, (937/6250)⟩, ⟨68, true, (27729/200000)⟩, ⟨456, true, (182881/1000000)⟩, ⟨567, true, (145109/1000000)⟩, ⟨169, true, (121973/1000000)⟩, ⟨147, true, (142623/1000000)⟩, ⟨256, true, (21963/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨569, true, (25307/250000)⟩, ⟨368, true, (937/6250)⟩, ⟨68, true, (27729/200000)⟩, ⟨456, true, (182881/1000000)⟩, ⟨567, true, (145109/1000000)⟩, ⟨169, true, (121973/1000000)⟩, ⟨147, true, (142623/1000000)⟩, ⟨256, true, (21963/200000)⟩, ⟨15, true, (6153/50000)⟩, ⟨123, true, (162241/500000)⟩, ⟨13, true, (74893/250000)⟩, ⟨24, true, (44711/125000)⟩, ⟨278, true, (73553/500000)⟩, ⟨156, true, (123079/1000000)⟩, ⟨257, true, (134303/1000000)⟩, ⟨259, true, (125053/1000000)⟩, ⟨38, true, (24097/200000)⟩, ⟨146, true, (162809/1000000)⟩, ⟨59, true, (9559/100000)⟩, ⟨248, true, (61687/500000)⟩, ⟨234, true, (5079/40000)⟩, ⟨236, true, (69241/500000)⟩, ⟨358, true, (61593/200000)⟩, ⟨346, true, (39707/125000)⟩, ⟨246, true, (168681/500000)⟩, ⟨124, true, (88671/125000)⟩, ⟨58, true, (704557/1000000)⟩, ⟨367, true, (16457/125000)⟩, ⟨267, true, (75681/500000)⟩, ⟨378, true, (24393/200000)⟩, ⟨568, false, (627543/1000000)⟩, ⟨346, false, (170373/250000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (3719/31250)⟩, ⟨158, false, (206056763/250000000)⟩, ⟨149, false, (14437485709/27500000000)⟩, ⟨148, false, (749211/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (174583/200000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨129, false, (1245947086259/2200000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨89, false, (109537/125000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (5249721477/8000000000)⟩, ⟨35, false, (7007/8000)⟩, ⟨29, false, (2974500853189/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25417/200000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2191732977/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1757694341/4000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5949752767/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 17, 19, 21, 22, 23, 25, 27, 28, 33, 34, 36, 44, 45, 47, 50, 53, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [46, 63, 71, 21, 12, 29, 54], ⟨678, true, (26193/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [46, 62, 15, 73, 74, 67, 23], ⟨378, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [46, 19, 73, 26, 22, 11], ⟨236, true, (34733/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [35, 61, 31, 75, 18, 62, 3], ⟨579, true, (49637/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [44, 65, 68, 71, 1, 28, 11], ⟨267, true, (76157/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [45, 66, 69, 72, 68, 22, 18], ⟨167, true, (109539/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [37, 64, 33, 73, 71, 68, 19], ⟨157, true, (267/1600)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [44, 61, 64, 13, 30, 70, 8], ⟨367, true, (65861/500000)⟩⟩]
def state36 : List Endpoint := [⟨367, true, (65861/500000)⟩, ⟨157, true, (267/1600)⟩, ⟨167, true, (109539/1000000)⟩, ⟨267, true, (76157/500000)⟩, ⟨579, true, (49637/500000)⟩, ⟨236, true, (34733/250000)⟩, ⟨378, true, (121973/1000000)⟩, ⟨678, true, (26193/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [43, 62, 63, 1, 89, 18, 24], ⟨37, true, (180803/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [39, 8, 64, 13, 35, 11], ⟨78, true, (2159/15625)⟩⟩, ⟨.polynomial 43, [35, 51], ⟨249, true, (199029/500000)⟩⟩, ⟨.polynomial 45, [86, 10], ⟨58, true, (352311/500000)⟩⟩, ⟨.polynomial 46, [70, 6], ⟨124, true, (709389/1000000)⟩⟩, ⟨.polynomial 65, [95, 91, 20], ⟨25, true, (59163/200000)⟩⟩, ⟨.polynomial 48, [5, 93, 81], ⟨34, true, (366803/1000000)⟩⟩, ⟨.polynomial 0, [95, 93, 18], ⟨45, true, (368881/1000000)⟩⟩]
def state37 : List Endpoint := [⟨45, true, (368881/1000000)⟩, ⟨34, true, (366803/1000000)⟩, ⟨25, true, (59163/200000)⟩, ⟨124, true, (709389/1000000)⟩, ⟨58, true, (352311/500000)⟩, ⟨249, true, (199029/500000)⟩, ⟨78, true, (2159/15625)⟩, ⟨37, true, (180803/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 49, [95, 6, 73], ⟨48, true, (20261/62500)⟩⟩, ⟨.polynomial 50, [95, 92, 21], ⟨57, true, (331109/1000000)⟩⟩, ⟨.polynomial 51, [95, 93, 12], ⟨17, true, (295539/1000000)⟩⟩, ⟨.polynomial 52, [16, 90, 82], ⟨123, true, (81233/250000)⟩⟩, ⟨.polynomial 53, [92, 15, 78], ⟨246, true, (169157/500000)⟩⟩, ⟨.polynomial 54, [92, 91, 26], ⟨129, true, (307973/1000000)⟩⟩, ⟨.polynomial 55, [89, 14, 80], ⟨346, true, (158861/500000)⟩⟩, ⟨.polynomial 56, [87, 21, 78], ⟨358, true, (307973/1000000)⟩⟩]
def state38 : List Endpoint := [⟨358, true, (307973/1000000)⟩, ⟨346, true, (158861/500000)⟩, ⟨129, true, (307973/1000000)⟩, ⟨246, true, (169157/500000)⟩, ⟨123, true, (81233/250000)⟩, ⟨17, true, (295539/1000000)⟩, ⟨57, true, (331109/1000000)⟩, ⟨48, true, (20261/62500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 57, [30, 81, 78], ⟨148, true, (328623/1000000)⟩⟩, ⟨.polynomial 2, [108, 13, 11, 41, 75], ⟨28, true, (28877/250000)⟩⟩, ⟨.polynomial 3, [11, 104, 107, 106, 74], ⟨36, true, (14199/125000)⟩⟩, ⟨.polynomial 4, [107, 15, 10, 105, 75], ⟨68, true, (17333/125000)⟩⟩, ⟨.polynomial 63, [48, 99, 8, 7, 72], ⟨236, true, (139461/1000000)⟩⟩, ⟨.polynomial 5, [9, 48, 102, 16, 71], ⟨234, true, (63647/500000)⟩⟩, ⟨.polynomial 6, [10, 6, 103, 95, 68], ⟨235, true, (20411/100000)⟩⟩, ⟨.polynomial 58, [1, 6, 18, 97, 70], ⟨248, true, (123499/1000000)⟩⟩]
def state39 : List Endpoint := [⟨248, true, (123499/1000000)⟩, ⟨235, true, (20411/100000)⟩, ⟨234, true, (63647/500000)⟩, ⟨236, true, (139461/1000000)⟩, ⟨68, true, (17333/125000)⟩, ⟨36, true, (14199/125000)⟩, ⟨28, true, (28877/250000)⟩, ⟨148, true, (328623/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨248, true, (123499/1000000)⟩, ⟨235, true, (20411/100000)⟩, ⟨234, true, (63647/500000)⟩, ⟨236, true, (139461/1000000)⟩, ⟨68, true, (17333/125000)⟩, ⟨36, true, (14199/125000)⟩, ⟨28, true, (28877/250000)⟩, ⟨358, true, (307973/1000000)⟩, ⟨346, true, (158861/500000)⟩, ⟨129, true, (307973/1000000)⟩, ⟨246, true, (169157/500000)⟩, ⟨123, true, (81233/250000)⟩, ⟨17, true, (295539/1000000)⟩, ⟨57, true, (331109/1000000)⟩, ⟨45, true, (368881/1000000)⟩, ⟨124, true, (709389/1000000)⟩, ⟨58, true, (352311/500000)⟩, ⟨249, true, (199029/500000)⟩, ⟨367, true, (65861/500000)⟩, ⟨157, true, (267/1600)⟩, ⟨267, true, (76157/500000)⟩, ⟨579, true, (49637/500000)⟩, ⟨378, true, (121973/1000000)⟩, ⟨678, true, (26193/250000)⟩, ⟨169, true, (121973/1000000)⟩, ⟨15, true, (6153/50000)⟩, ⟨24, true, (44711/125000)⟩, ⟨156, true, (123079/1000000)⟩, ⟨59, true, (9559/100000)⟩, ⟨568, false, (627543/1000000)⟩, ⟨346, false, (170373/250000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (3719/31250)⟩, ⟨158, false, (206056763/250000000)⟩, ⟨149, false, (14437485709/27500000000)⟩, ⟨148, false, (749211/1000000)⟩, ⟨134, false, (174583/200000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨129, false, (1245947086259/2200000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨89, false, (109537/125000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (5249721477/8000000000)⟩, ⟨35, false, (7007/8000)⟩, ⟨29, false, (2974500853189/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25417/200000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2191732977/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1757694341/4000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5949752767/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 21, 24, 25, 27, 28, 30, 31, 37, 40, 43, 45, 50, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 59, [16, 57, 28, 58, 46], ⟨589, true, (53927/500000)⟩⟩, ⟨.polynomial 60, [26, 0, 17, 55, 35], ⟨59, true, (95607/1000000)⟩⟩, ⟨.polynomial 10, [17, 63, 71, 68, 46], ⟨146, true, (40703/250000)⟩⟩, ⟨.polynomial 12, [9, 10, 19, 74, 44], ⟨38, true, (30137/250000)⟩⟩, ⟨.polynomial 13, [20, 27, 8, 57, 33], ⟨78, true, (13819/100000)⟩⟩, ⟨.polynomial 14, [22, 59, 14, 62, 40], ⟨259, true, (31267/250000)⟩⟩, ⟨.polynomial 19, [32, 68, 76, 85, 83, 7, 44], ⟨27, true, (171837/1000000)⟩⟩, ⟨.polynomial 23, [9, 26, 22, 69, 18, 66, 44], ⟨257, true, (13453/100000)⟩⟩]
def state40 : List Endpoint := [⟨257, true, (13453/100000)⟩, ⟨27, true, (171837/1000000)⟩, ⟨259, true, (31267/250000)⟩, ⟨78, true, (13819/100000)⟩, ⟨38, true, (30137/250000)⟩, ⟨146, true, (40703/250000)⟩, ⟨59, true, (95607/1000000)⟩, ⟨589, true, (53927/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 24, [15, 83, 24, 69, 4, 35, 56], ⟨168, true, (15557/125000)⟩⟩, ⟨.polynomial 61, [25, 33, 8, 84, 7, 0, 54], ⟨156, true, (61551/500000)⟩⟩, ⟨.polynomial 26, [12, 62, 25, 32, 21, 65, 47], ⟨278, true, (147303/1000000)⟩⟩, ⟨.polynomial 31, [89, 86, 8], ⟨14, true, (87203/250000)⟩⟩, ⟨.polynomial 32, [89, 7, 67], ⟨48, true, (32419/100000)⟩⟩, ⟨.polynomial 34, [16, 82, 74], ⟨123, true, (325461/1000000)⟩⟩, ⟨.polynomial 62, [26, 46], ⟨15, true, (123069/1000000)⟩⟩, ⟨.polynomial 64, [25, 58], ⟨256, true, (881/8000)⟩⟩]
def state41 : List Endpoint := [⟨256, true, (881/8000)⟩, ⟨15, true, (123069/1000000)⟩, ⟨123, true, (325461/1000000)⟩, ⟨48, true, (32419/100000)⟩, ⟨14, true, (87203/250000)⟩, ⟨278, true, (147303/1000000)⟩, ⟨156, true, (61551/500000)⟩, ⟨168, true, (15557/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [67, 86, 93, 9, 4, 31], ⟨147, true, (142627/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [67, 1, 93, 97, 91, 26, 71], ⟨169, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [67, 86, 90, 98, 31, 10, 39], ⟨567, true, (145203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [66, 80, 94, 24, 33, 86, 79], ⟨456, true, (91441/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [66, 0, 96, 98, 7, 36], ⟨68, true, (27733/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [53, 2, 94, 97, 17, 28, 43], ⟨368, true, (74983/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [66, 83, 91, 25, 16, 55, 76], ⟨569, true, (10123/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [67, 84, 92, 26, 12, 45, 75], ⟨678, true, (52401/500000)⟩⟩]
def state42 : List Endpoint := [⟨678, true, (52401/500000)⟩, ⟨569, true, (10123/100000)⟩, ⟨368, true, (74983/500000)⟩, ⟨68, true, (27733/200000)⟩, ⟨456, true, (91441/500000)⟩, ⟨567, true, (145203/1000000)⟩, ⟨169, true, (60987/500000)⟩, ⟨147, true, (142627/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨678, true, (52401/500000)⟩, ⟨569, true, (10123/100000)⟩, ⟨368, true, (74983/500000)⟩, ⟨68, true, (27733/200000)⟩, ⟨456, true, (91441/500000)⟩, ⟨567, true, (145203/1000000)⟩, ⟨169, true, (60987/500000)⟩, ⟨147, true, (142627/1000000)⟩, ⟨256, true, (881/8000)⟩, ⟨15, true, (123069/1000000)⟩, ⟨123, true, (325461/1000000)⟩, ⟨14, true, (87203/250000)⟩, ⟨156, true, (61551/500000)⟩, ⟨257, true, (13453/100000)⟩, ⟨259, true, (31267/250000)⟩, ⟨38, true, (30137/250000)⟩, ⟨146, true, (40703/250000)⟩, ⟨59, true, (95607/1000000)⟩, ⟨248, true, (123499/1000000)⟩, ⟨234, true, (63647/500000)⟩, ⟨358, true, (307973/1000000)⟩, ⟨346, true, (158861/500000)⟩, ⟨246, true, (169157/500000)⟩, ⟨58, true, (352311/500000)⟩, ⟨367, true, (65861/500000)⟩, ⟨267, true, (76157/500000)⟩, ⟨568, false, (627543/1000000)⟩, ⟨346, false, (170373/250000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (3719/31250)⟩, ⟨158, false, (206056763/250000000)⟩, ⟨149, false, (14437485709/27500000000)⟩, ⟨148, false, (749211/1000000)⟩, ⟨134, false, (174583/200000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨129, false, (1245947086259/2200000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨89, false, (109537/125000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (7007/8000)⟩, ⟨29, false, (2974500853189/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25417/200000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2191732977/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 21, 22, 24, 26, 31, 32, 34, 40, 42, 44, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 104, 105] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [40, 54, 13, 63, 64, 59, 20], ⟨378, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [40, 17, 63, 23, 20, 11], ⟨236, true, (1397/10000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [30, 53, 27, 65, 16, 54, 3], ⟨579, true, (99277/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [38, 57, 60, 63, 1, 25, 11], ⟨267, true, (76403/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [39, 58, 61, 64, 60, 20, 16], ⟨167, true, (13693/125000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [32, 56, 29, 65, 63, 60, 17], ⟨157, true, (166891/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [39, 53, 56, 13, 27, 62, 8], ⟨367, true, (131739/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [33, 7, 55, 12, 30, 10], ⟨78, true, (8639/62500)⟩⟩]
def state43 : List Endpoint := [⟨78, true, (8639/62500)⟩, ⟨367, true, (131739/1000000)⟩, ⟨157, true, (166891/1000000)⟩, ⟨167, true, (13693/125000)⟩, ⟨267, true, (76403/500000)⟩, ⟨579, true, (99277/1000000)⟩, ⟨236, true, (1397/10000)⟩, ⟨378, true, (60987/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 45, [74, 8], ⟨58, true, (176163/250000)⟩⟩, ⟨.polynomial 46, [60, 4], ⟨124, true, (354697/500000)⟩⟩, ⟨.polynomial 65, [81, 78, 18], ⟨25, true, (2369/8000)⟩⟩, ⟨.polynomial 49, [80, 3, 61], ⟨48, true, (5066/15625)⟩⟩, ⟨.polynomial 50, [80, 78, 17], ⟨57, true, (331203/1000000)⟩⟩, ⟨.polynomial 51, [80, 79, 8], ⟨17, true, (36943/125000)⟩⟩, ⟨.polynomial 52, [12, 76, 70], ⟨123, true, (3257/10000)⟩⟩, ⟨.polynomial 53, [78, 11, 66], ⟨246, true, (169403/500000)⟩⟩]
def state44 : List Endpoint := [⟨246, true, (169403/500000)⟩, ⟨123, true, (3257/10000)⟩, ⟨17, true, (36943/125000)⟩, ⟨57, true, (331203/1000000)⟩, ⟨48, true, (5066/15625)⟩, ⟨25, true, (2369/8000)⟩, ⟨124, true, (354697/500000)⟩, ⟨58, true, (176163/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 54, [78, 77, 22], ⟨129, true, (153987/500000)⟩⟩, ⟨.polynomial 55, [77, 10, 68], ⟨346, true, (317739/1000000)⟩⟩, ⟨.polynomial 56, [75, 17, 66], ⟨358, true, (153987/500000)⟩⟩, ⟨.polynomial 57, [26, 69, 66], ⟨148, true, (328627/1000000)⟩⟩, ⟨.polynomial 2, [92, 11, 9, 35, 64], ⟨28, true, (4623/40000)⟩⟩, ⟨.polynomial 4, [91, 12, 9, 89, 64], ⟨68, true, (69337/500000)⟩⟩, ⟨.polynomial 63, [41, 84, 7, 6, 61], ⟨236, true, (17497/125000)⟩⟩, ⟨.polynomial 5, [8, 41, 87, 13, 60], ⟨234, true, (127457/1000000)⟩⟩]
def state45 : List Endpoint := [⟨234, true, (127457/1000000)⟩, ⟨236, true, (17497/125000)⟩, ⟨68, true, (69337/500000)⟩, ⟨28, true, (4623/40000)⟩, ⟨148, true, (328627/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨346, true, (317739/1000000)⟩, ⟨129, true, (153987/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 58, [0, 4, 14, 83, 58], ⟨248, true, (61781/500000)⟩⟩, ⟨.polynomial 59, [16, 77, 42, 78, 68], ⟨589, true, (5393/50000)⟩⟩, ⟨.polynomial 60, [35, 0, 17, 75, 57], ⟨59, true, (95613/1000000)⟩⟩, ⟨.polynomial 12, [6, 8, 18, 91, 65], ⟨38, true, (1884/15625)⟩⟩, ⟨.polynomial 13, [19, 28, 6, 76, 54], ⟨78, true, (13823/100000)⟩⟩, ⟨.polynomial 23, [5, 23, 19, 86, 14, 83, 63], ⟨257, true, (67323/500000)⟩⟩, ⟨.polynomial 24, [11, 97, 21, 86, 2, 42, 74], ⟨168, true, (62233/500000)⟩⟩, ⟨.polynomial 61, [22, 37, 5, 98, 4, 0, 73], ⟨156, true, (123109/1000000)⟩⟩]
def state46 : List Endpoint := [⟨156, true, (123109/1000000)⟩, ⟨168, true, (62233/500000)⟩, ⟨257, true, (67323/500000)⟩, ⟨78, true, (13823/100000)⟩, ⟨38, true, (1884/15625)⟩, ⟨59, true, (95613/1000000)⟩, ⟨589, true, (5393/50000)⟩, ⟨248, true, (61781/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨156, true, (123109/1000000)⟩, ⟨257, true, (67323/500000)⟩, ⟨78, true, (13823/100000)⟩, ⟨38, true, (1884/15625)⟩, ⟨59, true, (95613/1000000)⟩, ⟨248, true, (61781/500000)⟩, ⟨234, true, (127457/1000000)⟩, ⟨236, true, (17497/125000)⟩, ⟨148, true, (328627/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨346, true, (317739/1000000)⟩, ⟨129, true, (153987/500000)⟩, ⟨246, true, (169403/500000)⟩, ⟨123, true, (3257/10000)⟩, ⟨17, true, (36943/125000)⟩, ⟨57, true, (331203/1000000)⟩, ⟨124, true, (354697/500000)⟩, ⟨58, true, (176163/250000)⟩, ⟨367, true, (131739/1000000)⟩, ⟨579, true, (99277/1000000)⟩, ⟨378, true, (60987/500000)⟩, ⟨456, true, (91441/500000)⟩, ⟨169, true, (60987/500000)⟩, ⟨147, true, (142627/1000000)⟩, ⟨14, true, (87203/250000)⟩, ⟨146, true, (40703/250000)⟩, ⟨568, false, (627543/1000000)⟩, ⟨346, false, (170373/250000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (3719/31250)⟩, ⟨158, false, (206056763/250000000)⟩, ⟨149, false, (14437485709/27500000000)⟩, ⟨148, false, (749211/1000000)⟩, ⟨134, false, (174583/200000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨129, false, (1245947086259/2200000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨89, false, (109537/125000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (7007/8000)⟩, ⟨29, false, (2974500853189/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25417/200000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2191732977/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 2, 3, 4, 5, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25, 29, 31, 36, 38, 39, 43, 48, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 26, [6, 47, 16, 20, 13, 50, 34], ⟨278, true, (36851/250000)⟩⟩, ⟨.polynomial 32, [70, 3, 51], ⟨48, true, (32423/100000)⟩⟩, ⟨.polynomial 34, [9, 64, 58], ⟨123, true, (40747/125000)⟩⟩, ⟨.polynomial 62, [17, 32], ⟨15, true, (123071/1000000)⟩⟩, ⟨.polynomial 64, [16, 44], ⟨256, true, (22057/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [50, 66, 70, 76, 20, 6, 24], ⟨567, true, (145241/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [49, 27, 74, 76, 4, 23], ⟨68, true, (5547/40000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [36, 1, 73, 75, 10, 16, 27], ⟨368, true, (74993/500000)⟩⟩]
def state47 : List Endpoint := [⟨368, true, (74993/500000)⟩, ⟨68, true, (5547/40000)⟩, ⟨567, true, (145241/1000000)⟩, ⟨256, true, (22057/200000)⟩, ⟨15, true, (123071/1000000)⟩, ⟨123, true, (40747/125000)⟩, ⟨48, true, (32423/100000)⟩, ⟨278, true, (36851/250000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [49, 64, 70, 15, 7, 28, 55], ⟨678, true, (6551/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [48, 34, 71, 21, 15, 6], ⟨236, true, (1401/10000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [45, 64, 67, 70, 0, 22, 5], ⟨267, true, (7653/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [46, 65, 68, 71, 67, 36, 11], ⟨167, true, (21909/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [39, 63, 30, 72, 70, 67, 12], ⟨157, true, (10431/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [46, 60, 63, 36, 23, 69, 5], ⟨367, true, (26349/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [40, 5, 62, 8, 31, 7], ⟨78, true, (69123/500000)⟩⟩, ⟨.polynomial 43, [31, 51], ⟨249, true, (398073/1000000)⟩⟩]
def state48 : List Endpoint := [⟨249, true, (398073/1000000)⟩, ⟨78, true, (69123/500000)⟩, ⟨367, true, (26349/200000)⟩, ⟨157, true, (10431/62500)⟩, ⟨167, true, (21909/200000)⟩, ⟨267, true, (7653/50000)⟩, ⟨236, true, (1401/10000)⟩, ⟨678, true, (6551/62500)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 45, [82, 7], ⟨58, true, (352333/500000)⟩⟩, ⟨.polynomial 46, [68, 5], ⟨124, true, (141879/200000)⟩⟩, ⟨.polynomial 65, [89, 86, 13], ⟨25, true, (59257/200000)⟩⟩, ⟨.polynomial 49, [88, 4, 69], ⟨48, true, (162123/500000)⟩⟩, ⟨.polynomial 50, [88, 86, 14], ⟨57, true, (331241/1000000)⟩⟩, ⟨.polynomial 52, [11, 83, 77], ⟨123, true, (3261/10000)⟩⟩, ⟨.polynomial 53, [85, 11, 73], ⟨246, true, (16953/50000)⟩⟩, ⟨.polynomial 2, [95, 6, 4, 26, 67], ⟨28, true, (14451/125000)⟩⟩]
def state49 : List Endpoint := [⟨28, true, (14451/125000)⟩, ⟨246, true, (16953/50000)⟩, ⟨123, true, (3261/10000)⟩, ⟨57, true, (331241/1000000)⟩, ⟨48, true, (162123/500000)⟩, ⟨25, true, (59257/200000)⟩, ⟨124, true, (141879/200000)⟩, ⟨58, true, (352333/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 4, [94, 7, 4, 92, 67], ⟨68, true, (138679/1000000)⟩⟩, ⟨.polynomial 63, [31, 87, 3, 2, 64], ⟨236, true, (140243/1000000)⟩⟩, ⟨.polynomial 5, [4, 31, 90, 8, 63], ⟨234, true, (127541/1000000)⟩⟩, ⟨.polynomial 58, [0, 35, 9, 86, 61], ⟨248, true, (61797/500000)⟩⟩, ⟨.polynomial 59, [11, 80, 32, 81, 71], ⟨589, true, (107863/1000000)⟩⟩, ⟨.polynomial 60, [25, 0, 12, 78, 60], ⟨59, true, (19123/200000)⟩⟩, ⟨.polynomial 12, [6, 39, 13, 94, 68], ⟨38, true, (12059/100000)⟩⟩, ⟨.polynomial 14, [15, 80, 42, 83, 63], ⟨259, true, (125071/1000000)⟩⟩]
def state50 : List Endpoint := [⟨259, true, (125071/1000000)⟩, ⟨38, true, (12059/100000)⟩, ⟨59, true, (19123/200000)⟩, ⟨589, true, (107863/1000000)⟩, ⟨248, true, (61797/500000)⟩, ⟨234, true, (127541/1000000)⟩, ⟨236, true, (140243/1000000)⟩, ⟨68, true, (138679/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨259, true, (125071/1000000)⟩, ⟨38, true, (12059/100000)⟩, ⟨59, true, (19123/200000)⟩, ⟨589, true, (107863/1000000)⟩, ⟨248, true, (61797/500000)⟩, ⟨234, true, (127541/1000000)⟩, ⟨236, true, (140243/1000000)⟩, ⟨68, true, (138679/1000000)⟩, ⟨246, true, (16953/50000)⟩, ⟨123, true, (3261/10000)⟩, ⟨57, true, (331241/1000000)⟩, ⟨124, true, (141879/200000)⟩, ⟨58, true, (352333/500000)⟩, ⟨367, true, (26349/200000)⟩, ⟨157, true, (10431/62500)⟩, ⟨267, true, (7653/50000)⟩, ⟨15, true, (123071/1000000)⟩, ⟨156, true, (123109/1000000)⟩, ⟨148, true, (328627/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨579, true, (99277/1000000)⟩, ⟨378, true, (60987/500000)⟩, ⟨456, true, (91441/500000)⟩, ⟨169, true, (60987/500000)⟩, ⟨14, true, (87203/250000)⟩, ⟨146, true, (40703/250000)⟩, ⟨568, false, (627543/1000000)⟩, ⟨346, false, (170373/250000)⟩, ⟨246, false, (597/1000)⟩, ⟨359, true, (3719/31250)⟩, ⟨158, false, (206056763/250000000)⟩, ⟨134, false, (174583/200000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨89, false, (109537/125000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (7007/8000)⟩, ⟨29, false, (2974500853189/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25417/200000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2191732977/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 18, 19, 21, 28, 32, 40, 41, 43, 51, 52, 53, 54, 56, 57, 58, 59, 60, 62, 63, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 23, [5, 14, 11, 54, 9, 51, 32], ⟨257, true, (67353/500000)⟩⟩, ⟨.polynomial 24, [20, 65, 13, 54, 2, 18, 42], ⟨168, true, (124471/1000000)⟩⟩, ⟨.polynomial 61, [14, 26, 5, 66, 4, 0, 41], ⟨156, true, (123113/1000000)⟩⟩, ⟨.polynomial 26, [8, 47, 14, 25, 12, 50, 35], ⟨278, true, (29491/200000)⟩⟩, ⟨.polynomial 34, [10, 63, 57], ⟨123, true, (326243/1000000)⟩⟩, ⟨.polynomial 64, [13, 42], ⟨256, true, (3449/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [48, 64, 68, 74, 16, 5, 27], ⟨567, true, (72629/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [45, 60, 66, 13, 7, 37, 53], ⟨569, true, (101231/1000000)⟩⟩]
def state51 : List Endpoint := [⟨569, true, (101231/1000000)⟩, ⟨567, true, (72629/500000)⟩, ⟨256, true, (3449/31250)⟩, ⟨123, true, (326243/1000000)⟩, ⟨278, true, (29491/200000)⟩, ⟨156, true, (123113/1000000)⟩, ⟨168, true, (124471/1000000)⟩, ⟨257, true, (67353/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [46, 61, 67, 14, 4, 30, 52], ⟨678, true, (104823/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [45, 35, 68, 17, 14, 4], ⟨236, true, (35077/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [39, 58, 25, 70, 10, 59, 2], ⟨579, true, (49639/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [44, 62, 65, 68, 1, 19, 5], ⟨267, true, (19149/125000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [40, 60, 25, 69, 67, 64, 9], ⟨157, true, (166899/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [40, 4, 58, 6, 25, 20], ⟨78, true, (138257/1000000)⟩⟩, ⟨.polynomial 45, [77, 5], ⟨58, true, (704673/1000000)⟩⟩, ⟨.polynomial 65, [83, 80, 9], ⟨25, true, (18523/62500)⟩⟩]
def state52 : List Endpoint := [⟨25, true, (18523/62500)⟩, ⟨58, true, (704673/1000000)⟩, ⟨78, true, (138257/1000000)⟩, ⟨157, true, (166899/1000000)⟩, ⟨267, true, (19149/125000)⟩, ⟨579, true, (49639/500000)⟩, ⟨236, true, (35077/250000)⟩, ⟨678, true, (104823/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 49, [82, 2, 63], ⟨48, true, (324257/1000000)⟩⟩, ⟨.polynomial 50, [82, 80, 10], ⟨57, true, (165629/500000)⟩⟩, ⟨.polynomial 52, [8, 77, 71], ⟨123, true, (81577/250000)⟩⟩, ⟨.polynomial 53, [79, 7, 67], ⟨246, true, (42399/125000)⟩⟩, ⟨.polynomial 2, [89, 5, 4, 21, 61], ⟨28, true, (37/320)⟩⟩, ⟨.polynomial 4, [88, 6, 4, 86, 61], ⟨68, true, (138681/1000000)⟩⟩, ⟨.polynomial 63, [27, 81, 3, 2, 58], ⟨236, true, (70191/500000)⟩⟩, ⟨.polynomial 5, [4, 27, 84, 34, 57], ⟨234, true, (25517/200000)⟩⟩]
def state53 : List Endpoint := [⟨234, true, (25517/200000)⟩, ⟨236, true, (70191/500000)⟩, ⟨68, true, (138681/1000000)⟩, ⟨28, true, (37/320)⟩, ⟨246, true, (42399/125000)⟩, ⟨123, true, (81577/250000)⟩, ⟨57, true, (165629/500000)⟩, ⟨48, true, (324257/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨234, true, (25517/200000)⟩, ⟨236, true, (70191/500000)⟩, ⟨68, true, (138681/1000000)⟩, ⟨28, true, (37/320)⟩, ⟨246, true, (42399/125000)⟩, ⟨123, true, (81577/250000)⟩, ⟨57, true, (165629/500000)⟩, ⟨58, true, (704673/1000000)⟩, ⟨157, true, (166899/1000000)⟩, ⟨579, true, (49639/500000)⟩, ⟨678, true, (104823/1000000)⟩, ⟨156, true, (123113/1000000)⟩, ⟨59, true, (19123/200000)⟩, ⟨124, true, (141879/200000)⟩, ⟨15, true, (123071/1000000)⟩, ⟨148, true, (328627/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨456, true, (91441/500000)⟩, ⟨169, true, (60987/500000)⟩, ⟨14, true, (87203/250000)⟩, ⟨146, true, (40703/250000)⟩, ⟨568, false, (627543/1000000)⟩, ⟨158, false, (206056763/250000000)⟩, ⟨134, false, (174583/200000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨89, false, (109537/125000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (7007/8000)⟩, ⟨29, false, (2974500853189/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 9, 11, 13, 15, 21, 26, 35, 40, 42, 43, 44, 46, 47, 48, 49, 50, 51, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 58, [0, 15, 13, 47, 25], ⟨248, true, (12361/100000)⟩⟩, ⟨.polynomial 59, [8, 43, 13, 44, 34], ⟨589, true, (13483/125000)⟩⟩, ⟨.polynomial 60, [16, 0, 9, 41, 26], ⟨59, true, (1494/15625)⟩⟩, ⟨.polynomial 12, [6, 19, 10, 55, 31], ⟨38, true, (120597/1000000)⟩⟩, ⟨.polynomial 13, [11, 14, 6, 42, 27], ⟨78, true, (69129/500000)⟩⟩, ⟨.polynomial 23, [5, 13, 18, 51, 10, 49, 30], ⟨257, true, (134737/1000000)⟩⟩, ⟨.polynomial 24, [22, 61, 13, 51, 2, 17, 40], ⟨168, true, (124473/1000000)⟩⟩, ⟨.polynomial 61, [14, 27, 5, 62, 4, 0, 39], ⟨156, true, (61557/500000)⟩⟩]
def state54 : List Endpoint := [⟨156, true, (61557/500000)⟩, ⟨168, true, (124473/1000000)⟩, ⟨257, true, (134737/1000000)⟩, ⟨78, true, (69129/500000)⟩, ⟨38, true, (120597/1000000)⟩, ⟨59, true, (1494/15625)⟩, ⟨589, true, (13483/125000)⟩, ⟨248, true, (12361/100000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 26, [8, 45, 21, 26, 13, 48, 33], ⟨278, true, (73741/500000)⟩⟩, ⟨.polynomial 32, [66, 4, 49], ⟨48, true, (162129/500000)⟩⟩, ⟨.polynomial 34, [11, 60, 55], ⟨123, true, (163191/500000)⟩⟩, ⟨.polynomial 64, [15, 41], ⟨256, true, (110411/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [47, 61, 65, 71, 18, 6, 21], ⟨567, true, (145267/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [46, 32, 69, 71, 3, 20], ⟨68, true, (69341/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [45, 59, 64, 15, 5, 32, 51], ⟨678, true, (104827/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [44, 37, 65, 19, 15, 4], ⟨236, true, (2194/15625)⟩⟩]
def state55 : List Endpoint := [⟨236, true, (2194/15625)⟩, ⟨678, true, (104827/1000000)⟩, ⟨68, true, (69341/500000)⟩, ⟨567, true, (145267/1000000)⟩, ⟨256, true, (110411/1000000)⟩, ⟨123, true, (163191/500000)⟩, ⟨48, true, (162129/500000)⟩, ⟨278, true, (73741/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [42, 60, 62, 64, 0, 20, 4], ⟨267, true, (153261/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [43, 61, 63, 65, 62, 39, 9], ⟨167, true, (54773/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [41, 3, 56, 5, 25, 4], ⟨78, true, (138263/1000000)⟩⟩, ⟨.polynomial 45, [73, 4], ⟨58, true, (704677/1000000)⟩⟩, ⟨.polynomial 46, [61, 2], ⟨124, true, (177349/250000)⟩⟩, ⟨.polynomial 65, [80, 77, 9], ⟨25, true, (296411/1000000)⟩⟩, ⟨.polynomial 49, [79, 3, 62], ⟨48, true, (324263/1000000)⟩⟩, ⟨.polynomial 50, [79, 77, 10], ⟨57, true, (331267/1000000)⟩⟩]
def state56 : List Endpoint := [⟨57, true, (331267/1000000)⟩, ⟨48, true, (324263/1000000)⟩, ⟨25, true, (296411/1000000)⟩, ⟨124, true, (177349/250000)⟩, ⟨58, true, (704677/1000000)⟩, ⟨78, true, (138263/1000000)⟩, ⟨167, true, (54773/500000)⟩, ⟨267, true, (153261/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨57, true, (331267/1000000)⟩, ⟨48, true, (324263/1000000)⟩, ⟨25, true, (296411/1000000)⟩, ⟨124, true, (177349/250000)⟩, ⟨58, true, (704677/1000000)⟩, ⟨267, true, (153261/1000000)⟩, ⟨236, true, (2194/15625)⟩, ⟨678, true, (104827/1000000)⟩, ⟨156, true, (61557/500000)⟩, ⟨38, true, (120597/1000000)⟩, ⟨248, true, (12361/100000)⟩, ⟨234, true, (25517/200000)⟩, ⟨157, true, (166899/1000000)⟩, ⟨579, true, (49639/500000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨14, true, (87203/250000)⟩, ⟨568, false, (627543/1000000)⟩, ⟨134, false, (174583/200000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (7007/8000)⟩, ⟨29, false, (2974500853189/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 7, 8, 9, 16, 20, 23, 24, 32, 33, 40, 41, 42, 45, 47, 49, 51, 52, 53, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 52, [6, 37, 34], ⟨123, true, (20401/62500)⟩⟩, ⟨.polynomial 53, [39, 6, 33], ⟨246, true, (339261/1000000)⟩⟩, ⟨.polynomial 2, [48, 6, 4, 11, 27], ⟨28, true, (57817/500000)⟩⟩, ⟨.polynomial 4, [47, 7, 4, 45, 27], ⟨68, true, (138683/1000000)⟩⟩, ⟨.polynomial 63, [15, 41, 3, 2, 26], ⟨236, true, (28091/200000)⟩⟩, ⟨.polynomial 5, [4, 15, 44, 8, 25], ⟨234, true, (127607/1000000)⟩⟩, ⟨.polynomial 7, [23, 44, 49, 9, 33], ⟨147, true, (35657/250000)⟩⟩, ⟨.polynomial 12, [4, 21, 11, 46, 28], ⟨38, true, (120601/1000000)⟩⟩]
def state57 : List Endpoint := [⟨38, true, (120601/1000000)⟩, ⟨147, true, (35657/250000)⟩, ⟨234, true, (127607/1000000)⟩, ⟨236, true, (28091/200000)⟩, ⟨68, true, (138683/1000000)⟩, ⟨28, true, (57817/500000)⟩, ⟨246, true, (339261/1000000)⟩, ⟨123, true, (20401/62500)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 13, [12, 15, 4, 37, 26], ⟨78, true, (17283/125000)⟩⟩, ⟨.polynomial 23, [3, 21, 12, 44, 8, 42, 28], ⟨257, true, (134753/1000000)⟩⟩, ⟨.polynomial 24, [24, 51, 14, 44, 2, 18, 35], ⟨168, true, (62237/500000)⟩⟩, ⟨.polynomial 26, [5, 39, 14, 27, 10, 42, 30], ⟨278, true, (18437/125000)⟩⟩, ⟨.polynomial 32, [55, 3, 43], ⟨48, true, (40533/125000)⟩⟩, ⟨.polynomial 66, [54, 9, 2], ⟨18, true, (356157/1000000)⟩⟩, ⟨.polynomial 34, [9, 51, 48], ⟨123, true, (65291/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [41, 51, 55, 60, 15, 5, 28], ⟨567, true, (145271/1000000)⟩⟩]
def state58 : List Endpoint := [⟨567, true, (145271/1000000)⟩, ⟨123, true, (65291/200000)⟩, ⟨18, true, (356157/1000000)⟩, ⟨48, true, (40533/125000)⟩, ⟨278, true, (18437/125000)⟩, ⟨168, true, (62237/500000)⟩, ⟨257, true, (134753/1000000)⟩, ⟨78, true, (17283/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨567, true, (145271/1000000)⟩, ⟨123, true, (65291/200000)⟩, ⟨18, true, (356157/1000000)⟩, ⟨48, true, (40533/125000)⟩, ⟨278, true, (18437/125000)⟩, ⟨147, true, (35657/250000)⟩, ⟨236, true, (28091/200000)⟩, ⟨68, true, (138683/1000000)⟩, ⟨124, true, (177349/250000)⟩, ⟨58, true, (704677/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨568, false, (627543/1000000)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 9, 11, 12, 19, 20, 30, 31, 32, 34, 39, 44, 45, 46, 50, 51, 52, 53, 55, 57, 62] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [14, 18, 21, 6, 4, 12, 15], ⟨678, true, (104829/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [14, 0, 17, 1, 10, 8], ⟨78, true, (69133/500000)⟩⟩]
def state59 : List Endpoint := [⟨78, true, (69133/500000)⟩, ⟨678, true, (104829/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-40533/125000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-704677/1000000),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-356157/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-65291/200000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-177349/250000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-153987/500000),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-153987/500000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-138683/1000000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-35657/250000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-69133/500000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (40533/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((40533/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (704677/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((704677/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (356157/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((356157/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (65291/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((65291/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (177349/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((177349/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (138683/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((138683/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (35657/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((35657/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (69133/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((69133/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((123729/1000000),(103273/200000)), ((124199/1000000),(10033/20000)), ((532227/1000000),(875801/1000000)), ((429241/1000000),(436249/500000)), ((429241/1000000),(875801/1000000)), ((545189/1000000),(436249/500000)), ((124199/1000000),(228079/500000)), ((65603/250000),(642579/1000000)), ((274917/500000),(220/251)), ((127233/500000),(182473/250000)), ((157219/200000),1), ((123729/1000000),(523771/1000000)), ((36601/250000),(31657/55000)), ((363703/500000),1)]

def box0 : Box := [((15463/125000),(258379/500000)), ((993/8000),(501893/1000000)), ((265979/500000),(7007/8000)), ((213583/500000),(174583/200000)), ((212359/500000),(7007/8000)), ((272317/500000),(174583/200000)), ((993/8000),(228311/500000)), ((129437/500000),(64303/100000)), ((546617/1000000),(220/251)), ((46439/200000),(365199/500000)), ((195833/250000),1), ((15463/125000),(263891/500000)), ((145839/1000000),(31657/55000)), ((724517/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(213583/500000)⟩, ⟨0,11,false,(548651/1000000)⟩, ⟨1,11,false,(263891/500000)⟩, ⟨2,0,false,(258379/500000)⟩, ⟨3,1,false,(501893/1000000)⟩, ⟨4,5,true,(272317/500000)⟩, ⟨5,12,true,(145839/1000000)⟩, ⟨6,10,true,(195833/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppmmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((15463/125000),(258379/500000)), ((993/8000),(501893/1000000)), ((265979/500000),(7007/8000)), ((213583/500000),(174583/200000)), ((212359/500000),(7007/8000)), ((272317/500000),(87261/100000)), ((124181/1000000),(228127/500000)), ((262387/1000000),(642713/1000000)), ((546617/1000000),(220/251)), ((63367/250000),(2921/4000)), ((195833/250000),1), ((15463/125000),(263891/500000)), ((145839/1000000),(31657/55000)), ((363317/500000),1)]
def cutGroup1 : List Cut := [⟨7,5,false,(87261/100000)⟩, ⟨7,13,true,(363317/500000)⟩, ⟨8,6,true,(124181/1000000)⟩, ⟨9,7,false,(642713/1000000)⟩, ⟨10,7,true,(262387/1000000)⟩, ⟨11,9,false,(2921/4000)⟩, ⟨12,9,true,(63367/250000)⟩, ⟨13,6,false,(228127/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((15463/125000),(258379/500000)), ((62091/500000),(501893/1000000)), ((265979/500000),(875819/1000000)), ((213583/500000),(4363/5000)), ((213583/500000),(875819/1000000)), ((272317/500000),(4363/5000)), ((124181/1000000),(228127/500000)), ((262387/1000000),(642713/1000000)), ((109329/200000),(220/251)), ((63367/250000),(2921/4000)), ((195833/250000),1), ((15463/125000),(263891/500000)), ((145839/1000000),(31657/55000)), ((363317/500000),1)]
def cutGroup2 : List Cut := [⟨14,8,true,(109329/200000)⟩, ⟨15,3,false,(87261/100000)⟩, ⟨16,2,false,(875819/1000000)⟩, ⟨17,4,false,(875819/1000000)⟩, ⟨18,3,false,(4363/5000)⟩, ⟨19,5,false,(4363/5000)⟩, ⟨20,1,true,(62091/500000)⟩, ⟨21,4,true,(213583/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123729/1000000),(516443/1000000)), ((62091/500000),(250851/500000)), ((266079/500000),(875819/1000000)), ((21447/50000),(4363/5000)), ((213583/500000),(875819/1000000)), ((545077/1000000),(4363/5000)), ((124181/1000000),(228127/500000)), ((262387/1000000),(642713/1000000)), ((109329/200000),(220/251)), ((63367/250000),(2921/4000)), ((195833/250000),1), ((123729/1000000),(525433/1000000)), ((145839/1000000),(31657/55000)), ((363317/500000),1)]
def cutGroup3 : List Cut := [⟨22,2,true,(266079/500000)⟩, ⟨23,0,true,(123729/1000000)⟩, ⟨0,3,true,(21447/50000)⟩, ⟨1,11,false,(525433/1000000)⟩, ⟨2,0,false,(516443/1000000)⟩, ⟨24,11,true,(123729/1000000)⟩, ⟨3,1,false,(250851/500000)⟩, ⟨4,5,true,(545077/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123729/1000000),(516443/1000000)), ((62091/500000),(250851/500000)), ((266079/500000),(875819/1000000)), ((21447/50000),(4363/5000)), ((213583/500000),(875819/1000000)), ((545077/1000000),(436261/500000)), ((124199/1000000),(228127/500000)), ((65603/250000),(128521/200000)), ((109329/200000),(220/251)), ((63367/250000),(729963/1000000)), ((156993/200000),1), ((123729/1000000),(525433/1000000)), ((146287/1000000),(31657/55000)), ((45453/62500),1)]
def cutGroup4 : List Cut := [⟨5,12,true,(146287/1000000)⟩, ⟨6,10,true,(156993/200000)⟩, ⟨7,5,false,(436261/500000)⟩, ⟨7,13,true,(45453/62500)⟩, ⟨8,6,true,(124199/1000000)⟩, ⟨9,7,false,(128521/200000)⟩, ⟨10,7,true,(65603/250000)⟩, ⟨11,9,false,(729963/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123729/1000000),(516443/1000000)), ((124199/1000000),(250851/500000)), ((266079/500000),(875801/1000000)), ((21447/50000),(436261/500000)), ((21447/50000),(875801/1000000)), ((545077/1000000),(436261/500000)), ((124199/1000000),(228089/500000)), ((65603/250000),(128521/200000)), ((548517/1000000),(220/251)), ((794/3125),(729963/1000000)), ((156993/200000),1), ((123729/1000000),(525433/1000000)), ((146287/1000000),(31657/55000)), ((45453/62500),1)]
def cutGroup5 : List Cut := [⟨12,9,true,(794/3125)⟩, ⟨13,6,false,(228089/500000)⟩, ⟨14,8,true,(548517/1000000)⟩, ⟨15,3,false,(436261/500000)⟩, ⟨16,2,false,(875801/1000000)⟩, ⟨17,4,false,(875801/1000000)⟩, ⟨20,1,true,(124199/1000000)⟩, ⟨21,4,true,(21447/50000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123729/1000000),(103273/200000)), ((124199/1000000),(10033/20000)), ((133053/250000),(875801/1000000)), ((429241/1000000),(436261/500000)), ((21447/50000),(875801/1000000)), ((545189/1000000),(436261/500000)), ((124199/1000000),(228089/500000)), ((65603/250000),(128521/200000)), ((548517/1000000),(220/251)), ((794/3125),(729963/1000000)), ((157219/200000),1), ((123729/1000000),(523771/1000000)), ((36601/250000),(31657/55000)), ((45453/62500),1)]
def cutGroup6 : List Cut := [⟨22,2,true,(133053/250000)⟩, ⟨0,3,true,(429241/1000000)⟩, ⟨1,11,false,(523771/1000000)⟩, ⟨2,0,false,(103273/200000)⟩, ⟨3,1,false,(10033/20000)⟩, ⟨4,5,true,(545189/1000000)⟩, ⟨5,12,true,(36601/250000)⟩, ⟨6,10,true,(157219/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123729/1000000),(103273/200000)), ((124199/1000000),(10033/20000)), ((133053/250000),(875801/1000000)), ((429241/1000000),(436249/500000)), ((21447/50000),(875801/1000000)), ((545189/1000000),(436249/500000)), ((124199/1000000),(228079/500000)), ((65603/250000),(642579/1000000)), ((274917/500000),(220/251)), ((127233/500000),(182473/250000)), ((157219/200000),1), ((123729/1000000),(523771/1000000)), ((36601/250000),(31657/55000)), ((363703/500000),1)]
def cutGroup7 : List Cut := [⟨7,5,false,(436249/500000)⟩, ⟨7,13,true,(363703/500000)⟩, ⟨9,7,false,(642579/1000000)⟩, ⟨11,9,false,(182473/250000)⟩, ⟨12,9,true,(127233/500000)⟩, ⟨13,6,false,(228079/500000)⟩, ⟨14,8,true,(274917/500000)⟩, ⟨15,3,false,(436249/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨21,4,true,(429241/1000000)⟩, ⟨22,2,true,(532227/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR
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
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  exact coordinate_bounds p hbox hs hstate59


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-54543627311/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((49074572549/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((93358441201/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((5981287157/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-38480563919/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((181044237/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((109181903151/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-4946179553/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((81097265553/2750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-103960527027/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    have hp : InTriangle (W 6) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) false
    exact h
  let tb19 := (Bracket.fact (0,4,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨158, false, (41196304473/50000000000)⟩, ⟨149, false, (7171292709/13750000000)⟩, ⟨148, false, (748769/1000000)⟩, ⟨145, false, (139089593587/250000000000)⟩, ⟨138, false, (686896074971/1000000000000)⟩, ⟨358, false, (260857040103/500000000000)⟩, ⟨134, false, (436249/500000)⟩, ⟨345, false, (139407019757/250000000000)⟩, ⟨129, false, (1132310727/2000000000)⟩, ⟨128, false, (829186455327/1000000000000)⟩, ⟨258, false, (419029229191/500000000000)⟩, ⟨124, false, (436249/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163942810449/250000000000)⟩, ⟨89, false, (876271/1000000)⟩, ⟨18, false, (748769/1000000)⟩, ⟨58, false, (876271/1000000)⟩, ⟨14, false, (748769/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (655772638969/1000000000000)⟩, ⟨35, false, (875801/1000000)⟩, ⟨34, false, (828266637533/1000000000000)⟩, ⟨29, false, (4750467069/8800000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (19579330513/200000000000)⟩, ⟨145, true, (63751/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (110592980243/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (110910406413/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (145252271469/500000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (47904863411/100000000000)⟩, ⟨34, true, (35791341903/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (41196304473/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((41196304473/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (7171292709/13750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((7171292709/13750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (748769/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((748769/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (139089593587/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((139089593587/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (686896074971/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((686896074971/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (260857040103/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((260857040103/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (436249/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((436249/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (139407019757/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((139407019757/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (1132310727/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((1132310727/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (829186455327/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((829186455327/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (419029229191/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((419029229191/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (436249/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((436249/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (163942810449/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((163942810449/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (876271/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((876271/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (748769/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((748769/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (876271/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((876271/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (748769/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((748769/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,1) true (655772638969/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((655772638969/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (875801/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((875801/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (828266637533/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((828266637533/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (4750467069/8800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((4750467069/8800000000))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (19579330513/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-19579330513/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (63751/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-63751/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (110592980243/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-110592980243/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (110910406413/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-110910406413/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (145252271469/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-145252271469/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (47904863411/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-47904863411/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (35791341903/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-35791341903/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(1,[256, 89]), (-1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (-1,[47, 235]), (1,[27, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := earSupportTerms (2,1,9,5,4) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 1 6 0 5 8 9
def clause : Clause := [[(-1,[58, 169]), (-1,[589, 16]), (1,[89, 156]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(-1,[234, 126]), (-1,[123, 246]), (1,[236, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (2,6,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,0,2,5,7⟩
def clause : Clause := [[(1,[24, 457]), (-1,[45, 247]), (-1,[47, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 1 9 5 4 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,1,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,6,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [72, 69, 37], ⟨45, true, (35487/125000)⟩⟩, ⟨.polynomial 1, [17, 70, 63], ⟨568, false, (690271/1000000)⟩⟩, ⟨.polynomial 2, [82, 69, 80, 76, 22], ⟨28, true, (103321/1000000)⟩⟩, ⟨.polynomial 3, [79, 72, 78, 75, 21], ⟨36, true, (103159/1000000)⟩⟩, ⟨.polynomial 4, [76, 71, 74, 73, 22], ⟨68, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [65, 59, 64, 62, 14], ⟨234, true, (109129/1000000)⟩⟩, ⟨.polynomial 6, [66, 48, 65, 50, 10], ⟨235, true, (5413/31250)⟩⟩, ⟨.polynomial 7, [80, 62, 78, 64, 31], ⟨147, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨147, true, (131143/1000000)⟩, ⟨235, true, (5413/31250)⟩, ⟨234, true, (109129/1000000)⟩, ⟨68, true, (131143/1000000)⟩, ⟨36, true, (103159/1000000)⟩, ⟨28, true, (103321/1000000)⟩, ⟨568, false, (690271/1000000)⟩, ⟨45, true, (35487/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 37, 52, 42, 11], ⟨359, true, (120583/1000000)⟩⟩, ⟨.polynomial 9, [53, 36, 52, 39, 14], ⟨157, true, (12859/100000)⟩⟩, ⟨.polynomial 10, [67, 51, 61, 57, 23], ⟨146, true, (161337/1000000)⟩⟩, ⟨.polynomial 11, [63, 52, 62, 55, 24], ⟨156, true, (51967/500000)⟩⟩, ⟨.polynomial 12, [9, 54, 79, 71, 22], ⟨38, true, (11141/100000)⟩⟩, ⟨.polynomial 13, [80, 38, 8, 40, 11], ⟨78, true, (111171/1000000)⟩⟩, ⟨.polynomial 14, [67, 43, 64, 48, 15], ⟨259, true, (99499/1000000)⟩⟩, ⟨.polynomial 15, [75, 87, 56, 94, 66, 91, 32], ⟨236, true, (104869/1000000)⟩⟩]
def state1 : List Endpoint := [⟨236, true, (104869/1000000)⟩, ⟨259, true, (99499/1000000)⟩, ⟨78, true, (111171/1000000)⟩, ⟨38, true, (11141/100000)⟩, ⟨156, true, (51967/500000)⟩, ⟨146, true, (161337/1000000)⟩, ⟨157, true, (12859/100000)⟩, ⟨359, true, (120583/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [44, 13, 65, 83, 1, 11, 30], ⟨256, true, (99511/1000000)⟩⟩, ⟨.polynomial 17, [61, 73, 5, 11, 58, 75, 28], ⟨356, true, (46049/250000)⟩⟩, ⟨.polynomial 18, [62, 73, 8, 12, 61, 75, 30], ⟨137, true, (347/2000)⟩⟩, ⟨.polynomial 19, [98, 62, 74, 94, 90, 12, 26], ⟨27, true, (77657/500000)⟩⟩, ⟨.polynomial 20, [76, 63, 53, 13, 75, 2, 27], ⟨267, true, (106139/1000000)⟩⟩, ⟨.polynomial 21, [20, 62, 90, 68, 93, 65, 40], ⟨456, true, (165913/1000000)⟩⟩, ⟨.polynomial 22, [91, 3, 85, 66, 90, 63, 41], ⟨567, true, (31727/250000)⟩⟩, ⟨.polynomial 23, [17, 13, 80, 66, 83, 59, 29], ⟨257, true, (29949/250000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (29949/250000)⟩, ⟨567, true, (31727/250000)⟩, ⟨456, true, (165913/1000000)⟩, ⟨267, true, (106139/1000000)⟩, ⟨27, true, (77657/500000)⟩, ⟨137, true, (347/2000)⟩, ⟨356, true, (46049/250000)⟩, ⟨256, true, (99511/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [66, 89, 91, 65, 11, 12, 44], ⟨168, true, (58271/500000)⟩⟩, ⟨.polynomial 25, [100, 50, 67, 88, 12, 2, 41], ⟨367, true, (24147/250000)⟩⟩, ⟨.polynomial 26, [20, 52, 83, 66, 86, 57, 32], ⟨278, true, (7209/62500)⟩⟩, ⟨.polynomial 27, [7, 98, 82], ⟨24, true, (170657/500000)⟩⟩, ⟨.polynomial 28, [105, 97, 11], ⟨25, true, (285511/1000000)⟩⟩, ⟨.polynomial 29, [25, 94, 70], ⟨13, true, (289159/1000000)⟩⟩, ⟨.polynomial 30, [102, 99, 8], ⟨45, true, (351913/1000000)⟩⟩, ⟨.polynomial 31, [103, 96, 20], ⟨14, true, (347337/1000000)⟩⟩]
def state3 : List Endpoint := [⟨14, true, (347337/1000000)⟩, ⟨45, true, (351913/1000000)⟩, ⟨13, true, (289159/1000000)⟩, ⟨25, true, (285511/1000000)⟩, ⟨24, true, (170657/500000)⟩, ⟨278, true, (7209/62500)⟩, ⟨367, true, (24147/250000)⟩, ⟨168, true, (58271/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [103, 18, 63], ⟨48, true, (297171/1000000)⟩⟩, ⟨.polynomial 33, [102, 96, 10], ⟨57, true, (78227/250000)⟩⟩, ⟨.polynomial 34, [18, 85, 75], ⟨123, true, (290869/1000000)⟩⟩, ⟨.polynomial 35, [46, 86, 24], ⟨246, false, (618161/1000000)⟩⟩, ⟨.polynomial 36, [47, 91, 28], ⟨127, false, (129671/200000)⟩⟩, ⟨.polynomial 37, [92, 16, 70], ⟨246, true, (292139/1000000)⟩⟩, ⟨.polynomial 38, [21, 89, 26], ⟨125, true, (59289/200000)⟩⟩, ⟨.polynomial 39, [85, 13, 72], ⟨346, true, (70647/250000)⟩⟩]
def state4 : List Endpoint := [⟨346, true, (70647/250000)⟩, ⟨125, true, (59289/200000)⟩, ⟨246, true, (292139/1000000)⟩, ⟨127, false, (129671/200000)⟩, ⟨246, false, (618161/1000000)⟩, ⟨123, true, (290869/1000000)⟩, ⟨57, true, (78227/250000)⟩, ⟨48, true, (297171/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨346, true, (70647/250000)⟩, ⟨125, true, (59289/200000)⟩, ⟨246, true, (292139/1000000)⟩, ⟨127, false, (129671/200000)⟩, ⟨246, false, (618161/1000000)⟩, ⟨123, true, (290869/1000000)⟩, ⟨57, true, (78227/250000)⟩, ⟨48, true, (297171/1000000)⟩, ⟨14, true, (347337/1000000)⟩, ⟨45, true, (351913/1000000)⟩, ⟨13, true, (289159/1000000)⟩, ⟨25, true, (285511/1000000)⟩, ⟨24, true, (170657/500000)⟩, ⟨278, true, (7209/62500)⟩, ⟨168, true, (58271/500000)⟩, ⟨257, true, (29949/250000)⟩, ⟨27, true, (77657/500000)⟩, ⟨137, true, (347/2000)⟩, ⟨256, true, (99511/1000000)⟩, ⟨259, true, (99499/1000000)⟩, ⟨38, true, (11141/100000)⟩, ⟨146, true, (161337/1000000)⟩, ⟨359, true, (120583/1000000)⟩, ⟨36, true, (103159/1000000)⟩, ⟨158, false, (41196304473/50000000000)⟩, ⟨149, false, (7171292709/13750000000)⟩, ⟨148, false, (748769/1000000)⟩, ⟨145, false, (139089593587/250000000000)⟩, ⟨138, false, (686896074971/1000000000000)⟩, ⟨134, false, (436249/500000)⟩, ⟨345, false, (139407019757/250000000000)⟩, ⟨129, false, (1132310727/2000000000)⟩, ⟨128, false, (829186455327/1000000000000)⟩, ⟨258, false, (419029229191/500000000000)⟩, ⟨124, false, (436249/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163942810449/250000000000)⟩, ⟨89, false, (876271/1000000)⟩, ⟨18, false, (748769/1000000)⟩, ⟨58, false, (876271/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (655772638969/1000000000000)⟩, ⟨35, false, (875801/1000000)⟩, ⟨34, false, (828266637533/1000000000000)⟩, ⟨29, false, (4750467069/8800000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63751/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (110592980243/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (110910406413/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47904863411/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 20, 21, 23, 25, 27, 29, 31, 36, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 66, 67, 69, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 95, 97, 99, 101, 103, 104, 105, 106, 107, 109, 111, 112, 115, 117, 120] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [8, 40], ⟨15, true, (56531/500000)⟩⟩, ⟨.polynomial 41, [52, 5], ⟨248, true, (11041/100000)⟩⟩, ⟨.polynomial 42, [7, 5], ⟨237, true, (53261/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,5, false⟩, [49, 72, 82, 19, 48, 43], ⟨57, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [50, 73, 83, 20, 24, 75, 66], ⟨378, true, (95481/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [51, 74, 84, 21, 13, 75], ⟨147, true, (70177/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [52, 75, 85, 22, 82, 25, 59], ⟨579, true, (751/8000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [52, 25, 85, 89, 53, 42], ⟨246, false, (597/1000)⟩⟩]
def state5 : List Endpoint := [⟨246, false, (597/1000)⟩, ⟨579, true, (751/8000)⟩, ⟨147, true, (70177/500000)⟩, ⟨378, true, (95481/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨237, true, (53261/500000)⟩, ⟨248, true, (11041/100000)⟩, ⟨15, true, (56531/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [53, 26, 86, 90, 82, 75, 57], ⟨169, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [53, 75, 81, 91, 15, 24, 2], ⟨567, true, (5443/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [51, 68, 85, 33, 19, 75, 66], ⟨456, true, (45203/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [51, 0, 89, 91, 18, 88], ⟨68, true, (16699/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [52, 1, 90, 92, 55, 42], ⟨346, false, (340077/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [53, 2, 91, 93, 52, 67], ⟨568, false, (25101/40000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [10, 4, 87, 92, 34, 73, 9], ⟨368, true, (1277/10000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [53, 29, 3, 90, 98, 20, 86], ⟨236, true, (64151/500000)⟩⟩]
def state6 : List Endpoint := [⟨236, true, (64151/500000)⟩, ⟨368, true, (1277/10000)⟩, ⟨568, false, (25101/40000)⟩, ⟨346, false, (340077/500000)⟩, ⟨68, true, (16699/125000)⟩, ⟨456, true, (45203/250000)⟩, ⟨567, true, (5443/40000)⟩, ⟨169, true, (118069/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [52, 74, 84, 0, 17, 77], ⟨156, true, (104777/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [53, 75, 85, 1, 36, 39, 66], ⟨569, true, (97833/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [54, 76, 86, 2, 31, 13, 65], ⟨678, true, (2413/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [54, 74, 34, 88, 90, 81, 78], ⟨378, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [51, 11, 86, 88, 17, 37, 77], ⟨367, true, (109043/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [51, 76, 81, 84, 104, 33, 32], ⟨27, true, (166519/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [52, 77, 82, 85, 6, 24, 40], ⟨267, true, (68219/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [53, 78, 83, 86, 81, 44, 6], ⟨167, true, (106361/1000000)⟩⟩]
def state7 : List Endpoint := [⟨167, true, (106361/1000000)⟩, ⟨267, true, (68219/500000)⟩, ⟨27, true, (166519/1000000)⟩, ⟨367, true, (109043/1000000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨678, true, (2413/25000)⟩, ⟨569, true, (97833/1000000)⟩, ⟨156, true, (104777/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [53, 18, 41, 87, 46, 77, 73], ⟨579, true, (97437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [12, 77, 4, 88, 86, 81, 8], ⟨157, true, (7729/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [52, 73, 76, 20, 26, 84, 11], ⟨367, true, (123051/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [51, 74, 75, 1, 108, 37, 47], ⟨37, true, (17297/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [14, 9, 76, 18, 105, 16], ⟨78, true, (126543/1000000)⟩⟩, ⟨.polynomial 43, [99, 60], ⟨249, true, (194767/500000)⟩⟩, ⟨.polynomial 44, [100, 65], ⟨125, true, (322933/1000000)⟩⟩, ⟨.polynomial 45, [104, 12], ⟨58, true, (69637/100000)⟩⟩]
def state8 : List Endpoint := [⟨58, true, (69637/100000)⟩, ⟨125, true, (322933/1000000)⟩, ⟨249, true, (194767/500000)⟩, ⟨78, true, (126543/1000000)⟩, ⟨37, true, (17297/100000)⟩, ⟨367, true, (123051/1000000)⟩, ⟨157, true, (7729/50000)⟩, ⟨579, true, (97437/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨58, true, (69637/100000)⟩, ⟨125, true, (322933/1000000)⟩, ⟨249, true, (194767/500000)⟩, ⟨78, true, (126543/1000000)⟩, ⟨37, true, (17297/100000)⟩, ⟨367, true, (123051/1000000)⟩, ⟨157, true, (7729/50000)⟩, ⟨579, true, (97437/1000000)⟩, ⟨167, true, (106361/1000000)⟩, ⟨267, true, (68219/500000)⟩, ⟨27, true, (166519/1000000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨678, true, (2413/25000)⟩, ⟨569, true, (97833/1000000)⟩, ⟨236, true, (64151/500000)⟩, ⟨568, false, (25101/40000)⟩, ⟨346, false, (340077/500000)⟩, ⟨456, true, (45203/250000)⟩, ⟨567, true, (5443/40000)⟩, ⟨169, true, (118069/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨147, true, (70177/500000)⟩, ⟨57, false, (597/1000)⟩, ⟨248, true, (11041/100000)⟩, ⟨15, true, (56531/500000)⟩, ⟨25, true, (285511/1000000)⟩, ⟨38, true, (11141/100000)⟩, ⟨359, true, (120583/1000000)⟩, ⟨158, false, (41196304473/50000000000)⟩, ⟨149, false, (7171292709/13750000000)⟩, ⟨148, false, (748769/1000000)⟩, ⟨145, false, (139089593587/250000000000)⟩, ⟨138, false, (686896074971/1000000000000)⟩, ⟨134, false, (436249/500000)⟩, ⟨345, false, (139407019757/250000000000)⟩, ⟨129, false, (1132310727/2000000000)⟩, ⟨128, false, (829186455327/1000000000000)⟩, ⟨258, false, (419029229191/500000000000)⟩, ⟨124, false, (436249/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163942810449/250000000000)⟩, ⟨89, false, (876271/1000000)⟩, ⟨18, false, (748769/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (655772638969/1000000000000)⟩, ⟨35, false, (875801/1000000)⟩, ⟨29, false, (4750467069/8800000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63751/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (110592980243/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (110910406413/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47904863411/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 19, 21, 22, 23, 24, 26, 28, 30, 31, 43, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 96, 97, 98, 100, 101, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [53, 8], ⟨124, true, (706211/1000000)⟩⟩, ⟨.polynomial 47, [11, 76, 68], ⟨24, true, (352519/1000000)⟩⟩, ⟨.polynomial 48, [6, 77, 64], ⟨34, true, (35897/100000)⟩⟩, ⟨.polynomial 0, [79, 77, 20], ⟨45, true, (91703/250000)⟩⟩, ⟨.polynomial 49, [79, 7, 56], ⟨48, true, (312543/1000000)⟩⟩, ⟨.polynomial 50, [79, 75, 23], ⟨57, true, (12883/40000)⟩⟩, ⟨.polynomial 51, [78, 76, 14], ⟨17, true, (292361/1000000)⟩⟩, ⟨.polynomial 52, [21, 73, 65], ⟨123, true, (157151/500000)⟩⟩]
def state9 : List Endpoint := [⟨123, true, (157151/500000)⟩, ⟨17, true, (292361/1000000)⟩, ⟨57, true, (12883/40000)⟩, ⟨48, true, (312543/1000000)⟩, ⟨45, true, (91703/250000)⟩, ⟨34, true, (35897/100000)⟩, ⟨24, true, (352519/1000000)⟩, ⟨124, true, (706211/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [75, 17, 61], ⟨246, true, (161219/500000)⟩⟩, ⟨.polynomial 54, [75, 74, 28], ⟨129, true, (304069/1000000)⟩⟩, ⟨.polynomial 55, [72, 15, 63], ⟨346, true, (309051/1000000)⟩⟩, ⟨.polynomial 56, [70, 22, 61], ⟨358, true, (304069/1000000)⟩⟩, ⟨.polynomial 57, [33, 64, 61], ⟨148, true, (163177/500000)⟩⟩, ⟨.polynomial 2, [92, 13, 38, 39, 58], ⟨28, true, (55133/500000)⟩⟩, ⟨.polynomial 3, [11, 88, 91, 90, 57], ⟨36, true, (2259/20000)⟩⟩, ⟨.polynomial 4, [91, 15, 10, 89, 58], ⟨68, true, (135983/1000000)⟩⟩]
def state10 : List Endpoint := [⟨68, true, (135983/1000000)⟩, ⟨36, true, (2259/20000)⟩, ⟨28, true, (55133/500000)⟩, ⟨148, true, (163177/500000)⟩, ⟨358, true, (304069/1000000)⟩, ⟨346, true, (309051/1000000)⟩, ⟨129, true, (304069/1000000)⟩, ⟨246, true, (161219/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [8, 39, 84, 15, 52], ⟨234, true, (60529/500000)⟩⟩, ⟨.polynomial 6, [9, 5, 85, 77, 49], ⟨235, true, (7961/40000)⟩⟩, ⟨.polynomial 58, [1, 5, 17, 79, 51], ⟨248, true, (30139/250000)⟩⟩, ⟨.polynomial 59, [19, 73, 92, 74, 62], ⟨589, true, (106393/1000000)⟩⟩, ⟨.polynomial 60, [44, 0, 20, 71, 48], ⟨59, true, (93201/1000000)⟩⟩, ⟨.polynomial 10, [20, 79, 87, 84, 61], ⟨146, true, (163069/1000000)⟩⟩, ⟨.polynomial 11, [23, 80, 88, 82, 62], ⟨156, true, (108533/1000000)⟩⟩, ⟨.polynomial 12, [9, 11, 23, 91, 60], ⟨38, true, (29321/250000)⟩⟩]
def state11 : List Endpoint := [⟨38, true, (29321/250000)⟩, ⟨156, true, (108533/1000000)⟩, ⟨146, true, (163069/1000000)⟩, ⟨59, true, (93201/1000000)⟩, ⟨589, true, (106393/1000000)⟩, ⟨248, true, (30139/250000)⟩, ⟨235, true, (7961/40000)⟩, ⟨234, true, (60529/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 13, [24, 36, 8, 74, 39], ⟨78, true, (127261/1000000)⟩⟩, ⟨.polynomial 14, [27, 76, 15, 79, 54], ⟨259, true, (123679/1000000)⟩⟩, ⟨.polynomial 16, [39, 12, 91, 26, 0, 10, 67], ⟨256, true, (10541/100000)⟩⟩, ⟨.polynomial 19, [25, 86, 94, 104, 102, 9, 61], ⟨27, true, (4297/25000)⟩⟩, ⟨.polynomial 23, [11, 34, 27, 87, 20, 84, 61], ⟨257, true, (8139/62500)⟩⟩, ⟨.polynomial 24, [17, 101, 29, 87, 5, 6, 74], ⟨168, true, (120769/1000000)⟩⟩, ⟨.polynomial 61, [30, 49, 10, 102, 9, 0, 71], ⟨156, true, (23593/200000)⟩⟩, ⟨.polynomial 26, [14, 80, 30, 42, 23, 83, 64], ⟨278, true, (141971/1000000)⟩⟩]
def state12 : List Endpoint := [⟨278, true, (141971/1000000)⟩, ⟨156, true, (23593/200000)⟩, ⟨168, true, (120769/1000000)⟩, ⟨257, true, (8139/62500)⟩, ⟨27, true, (4297/25000)⟩, ⟨256, true, (10541/100000)⟩, ⟨259, true, (123679/1000000)⟩, ⟨78, true, (127261/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [4, 107, 99], ⟨24, true, (8947/25000)⟩⟩, ⟨.polynomial 28, [111, 107, 6], ⟨25, true, (29141/100000)⟩⟩, ⟨.polynomial 29, [19, 106, 92], ⟨13, true, (5979/20000)⟩⟩, ⟨.polynomial 31, [111, 107, 13], ⟨14, true, (349069/1000000)⟩⟩, ⟨.polynomial 32, [111, 11, 88], ⟨48, true, (313261/1000000)⟩⟩, ⟨.polynomial 62, [30, 59], ⟨15, true, (24349/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [86, 105, 113, 10, 2, 37], ⟨147, true, (142233/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [86, 12, 113, 117, 110, 29, 90], ⟨169, true, (15181/125000)⟩⟩]
def state13 : List Endpoint := [⟨169, true, (15181/125000)⟩, ⟨147, true, (142233/1000000)⟩, ⟨15, true, (24349/200000)⟩, ⟨48, true, (313261/1000000)⟩, ⟨14, true, (349069/1000000)⟩, ⟨13, true, (5979/20000)⟩, ⟨25, true, (29141/100000)⟩, ⟨24, true, (8947/25000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨169, true, (15181/125000)⟩, ⟨147, true, (142233/1000000)⟩, ⟨15, true, (24349/200000)⟩, ⟨48, true, (313261/1000000)⟩, ⟨13, true, (5979/20000)⟩, ⟨25, true, (29141/100000)⟩, ⟨24, true, (8947/25000)⟩, ⟨278, true, (141971/1000000)⟩, ⟨156, true, (23593/200000)⟩, ⟨168, true, (120769/1000000)⟩, ⟨257, true, (8139/62500)⟩, ⟨256, true, (10541/100000)⟩, ⟨259, true, (123679/1000000)⟩, ⟨38, true, (29321/250000)⟩, ⟨146, true, (163069/1000000)⟩, ⟨59, true, (93201/1000000)⟩, ⟨248, true, (30139/250000)⟩, ⟨234, true, (60529/500000)⟩, ⟨36, true, (2259/20000)⟩, ⟨358, true, (304069/1000000)⟩, ⟨346, true, (309051/1000000)⟩, ⟨246, true, (161219/500000)⟩, ⟨123, true, (157151/500000)⟩, ⟨57, true, (12883/40000)⟩, ⟨45, true, (91703/250000)⟩, ⟨124, true, (706211/1000000)⟩, ⟨58, true, (69637/100000)⟩, ⟨367, true, (123051/1000000)⟩, ⟨579, true, (97437/1000000)⟩, ⟨267, true, (68219/500000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨568, false, (25101/40000)⟩, ⟨346, false, (340077/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (120583/1000000)⟩, ⟨158, false, (41196304473/50000000000)⟩, ⟨149, false, (7171292709/13750000000)⟩, ⟨148, false, (748769/1000000)⟩, ⟨145, false, (139089593587/250000000000)⟩, ⟨138, false, (686896074971/1000000000000)⟩, ⟨134, false, (436249/500000)⟩, ⟨345, false, (139407019757/250000000000)⟩, ⟨129, false, (1132310727/2000000000)⟩, ⟨128, false, (829186455327/1000000000000)⟩, ⟨258, false, (419029229191/500000000000)⟩, ⟨124, false, (436249/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163942810449/250000000000)⟩, ⟨89, false, (876271/1000000)⟩, ⟨18, false, (748769/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (655772638969/1000000000000)⟩, ⟨35, false, (875801/1000000)⟩, ⟨29, false, (4750467069/8800000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63751/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (110592980243/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (110910406413/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47904863411/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 21, 23, 25, 28, 29, 31, 32, 34, 36, 39, 40, 45, 47, 49, 51, 55, 56, 60, 62, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [54, 73, 77, 85, 23, 10, 28], ⟨567, true, (28357/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [53, 67, 81, 19, 25, 73, 66], ⟨456, true, (7317/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [53, 0, 83, 85, 5, 28], ⟨68, true, (1701/12500)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [37, 2, 81, 84, 16, 22, 33], ⟨368, true, (146503/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [54, 13, 1, 84, 90, 26, 80], ⟨236, true, (133219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [53, 71, 79, 0, 17, 40, 64], ⟨569, true, (50631/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [54, 72, 80, 1, 13, 36, 63], ⟨678, true, (207/2000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [54, 71, 17, 82, 83, 76, 26], ⟨378, true, (15181/125000)⟩⟩]
def state14 : List Endpoint := [⟨378, true, (15181/125000)⟩, ⟨678, true, (207/2000)⟩, ⟨569, true, (50631/500000)⟩, ⟨236, true, (133219/1000000)⟩, ⟨368, true, (146503/1000000)⟩, ⟨68, true, (1701/12500)⟩, ⟨456, true, (7317/40000)⟩, ⟨567, true, (28357/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [41, 69, 37, 83, 20, 70, 2], ⟨579, true, (49533/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [51, 73, 76, 79, 4, 30, 20], ⟨267, true, (146243/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [52, 74, 77, 80, 76, 24, 18], ⟨167, true, (108849/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [43, 72, 38, 81, 79, 76, 19], ⟨157, true, (164047/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [50, 69, 72, 13, 32, 78, 8], ⟨367, true, (129997/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [49, 70, 71, 1, 97, 17, 26], ⟨37, true, (178623/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [45, 7, 72, 13, 40, 11], ⟨78, true, (67511/500000)⟩⟩, ⟨.polynomial 43, [40, 58], ⟨249, true, (99097/250000)⟩⟩]
def state15 : List Endpoint := [⟨249, true, (99097/250000)⟩, ⟨78, true, (67511/500000)⟩, ⟨37, true, (178623/1000000)⟩, ⟨367, true, (129997/1000000)⟩, ⟨157, true, (164047/1000000)⟩, ⟨167, true, (108849/1000000)⟩, ⟨267, true, (146243/1000000)⟩, ⟨579, true, (49533/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [94, 9], ⟨58, true, (14067/20000)⟩⟩, ⟨.polynomial 46, [78, 6], ⟨124, true, (708699/1000000)⟩⟩, ⟨.polynomial 48, [4, 100, 88], ⟨34, true, (364623/1000000)⟩⟩, ⟨.polynomial 0, [102, 100, 17], ⟨45, true, (14757/40000)⟩⟩, ⟨.polynomial 49, [102, 5, 80], ⟨48, true, (160511/500000)⟩⟩, ⟨.polynomial 50, [102, 99, 20], ⟨57, true, (65557/200000)⟩⟩, ⟨.polynomial 51, [102, 100, 11], ⟨17, true, (294849/1000000)⟩⟩, ⟨.polynomial 52, [18, 97, 89], ⟨123, true, (319219/1000000)⟩⟩]
def state16 : List Endpoint := [⟨123, true, (319219/1000000)⟩, ⟨17, true, (294849/1000000)⟩, ⟨57, true, (65557/200000)⟩, ⟨48, true, (160511/500000)⟩, ⟨45, true, (14757/40000)⟩, ⟨34, true, (364623/1000000)⟩, ⟨124, true, (708699/1000000)⟩, ⟨58, true, (14067/20000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 53, [99, 14, 85], ⟨246, true, (332243/1000000)⟩⟩, ⟨.polynomial 54, [99, 98, 25], ⟨129, true, (38431/125000)⟩⟩, ⟨.polynomial 55, [96, 13, 87], ⟨346, true, (315997/1000000)⟩⟩, ⟨.polynomial 56, [94, 19, 85], ⟨358, true, (38431/125000)⟩⟩, ⟨.polynomial 57, [29, 88, 85], ⟨148, true, (328233/1000000)⟩⟩, ⟨.polynomial 2, [115, 12, 34, 42, 82], ⟨28, true, (7107/62500)⟩⟩, ⟨.polynomial 3, [11, 111, 114, 113, 81], ⟨36, true, (7107/62500)⟩⟩, ⟨.polynomial 4, [114, 14, 10, 112, 82], ⟨68, true, (138067/1000000)⟩⟩]
def state17 : List Endpoint := [⟨68, true, (138067/1000000)⟩, ⟨36, true, (7107/62500)⟩, ⟨28, true, (7107/62500)⟩, ⟨148, true, (328233/1000000)⟩, ⟨358, true, (38431/125000)⟩, ⟨346, true, (315997/1000000)⟩, ⟨129, true, (38431/125000)⟩, ⟨246, true, (332243/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨68, true, (138067/1000000)⟩, ⟨36, true, (7107/62500)⟩, ⟨28, true, (7107/62500)⟩, ⟨148, true, (328233/1000000)⟩, ⟨358, true, (38431/125000)⟩, ⟨346, true, (315997/1000000)⟩, ⟨129, true, (38431/125000)⟩, ⟨246, true, (332243/1000000)⟩, ⟨123, true, (319219/1000000)⟩, ⟨17, true, (294849/1000000)⟩, ⟨57, true, (65557/200000)⟩, ⟨45, true, (14757/40000)⟩, ⟨124, true, (708699/1000000)⟩, ⟨58, true, (14067/20000)⟩, ⟨249, true, (99097/250000)⟩, ⟨367, true, (129997/1000000)⟩, ⟨157, true, (164047/1000000)⟩, ⟨267, true, (146243/1000000)⟩, ⟨579, true, (49533/500000)⟩, ⟨378, true, (15181/125000)⟩, ⟨678, true, (207/2000)⟩, ⟨169, true, (15181/125000)⟩, ⟨15, true, (24349/200000)⟩, ⟨24, true, (8947/25000)⟩, ⟨156, true, (23593/200000)⟩, ⟨59, true, (93201/1000000)⟩, ⟨248, true, (30139/250000)⟩, ⟨234, true, (60529/500000)⟩, ⟨568, false, (25101/40000)⟩, ⟨346, false, (340077/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (120583/1000000)⟩, ⟨158, false, (41196304473/50000000000)⟩, ⟨149, false, (7171292709/13750000000)⟩, ⟨148, false, (748769/1000000)⟩, ⟨145, false, (139089593587/250000000000)⟩, ⟨138, false, (686896074971/1000000000000)⟩, ⟨134, false, (436249/500000)⟩, ⟨345, false, (139407019757/250000000000)⟩, ⟨129, false, (1132310727/2000000000)⟩, ⟨128, false, (829186455327/1000000000000)⟩, ⟨258, false, (419029229191/500000000000)⟩, ⟨124, false, (436249/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163942810449/250000000000)⟩, ⟨89, false, (876271/1000000)⟩, ⟨18, false, (748769/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (655772638969/1000000000000)⟩, ⟨35, false, (875801/1000000)⟩, ⟨29, false, (4750467069/8800000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63751/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (110592980243/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (110910406413/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47904863411/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 19, 20, 22, 23, 24, 25, 32, 34, 38, 40, 47, 48, 49, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 63, [27, 71, 8, 7, 43], ⟨236, true, (6723/50000)⟩⟩, ⟨.polynomial 5, [9, 27, 74, 13, 42], ⟨234, true, (125897/1000000)⟩⟩, ⟨.polynomial 6, [10, 6, 75, 67, 39], ⟨235, true, (50693/250000)⟩⟩, ⟨.polynomial 58, [1, 6, 15, 69, 41], ⟨248, true, (61451/500000)⟩⟩, ⟨.polynomial 59, [17, 63, 29, 64, 52], ⟨589, true, (107361/1000000)⟩⟩, ⟨.polynomial 60, [27, 0, 18, 61, 38], ⟨59, true, (95253/1000000)⟩⟩, ⟨.polynomial 10, [18, 69, 77, 74, 51], ⟨146, true, (81711/500000)⟩⟩, ⟨.polynomial 12, [9, 11, 20, 80, 49], ⟨38, true, (119767/1000000)⟩⟩]
def state18 : List Endpoint := [⟨38, true, (119767/1000000)⟩, ⟨146, true, (81711/500000)⟩, ⟨59, true, (95253/1000000)⟩, ⟨589, true, (107361/1000000)⟩, ⟨248, true, (61451/500000)⟩, ⟨235, true, (50693/250000)⟩, ⟨234, true, (125897/1000000)⟩, ⟨236, true, (6723/50000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 13, [21, 28, 8, 63, 36], ⟨78, true, (136467/1000000)⟩⟩, ⟨.polynomial 14, [23, 65, 15, 68, 43], ⟨259, true, (1961/15625)⟩⟩, ⟨.polynomial 19, [33, 74, 82, 91, 89, 7, 49], ⟨27, true, (173399/1000000)⟩⟩, ⟨.polynomial 23, [9, 27, 23, 75, 19, 72, 49], ⟨257, true, (133237/1000000)⟩⟩, ⟨.polynomial 24, [16, 89, 25, 75, 4, 36, 62], ⟨168, true, (123467/1000000)⟩⟩, ⟨.polynomial 61, [26, 34, 8, 90, 7, 0, 59], ⟨156, true, (122297/1000000)⟩⟩, ⟨.polynomial 26, [12, 68, 26, 33, 22, 71, 52], ⟨278, true, (146093/1000000)⟩⟩, ⟨.polynomial 27, [4, 94, 87], ⟨24, true, (359399/1000000)⟩⟩]
def state19 : List Endpoint := [⟨24, true, (359399/1000000)⟩, ⟨278, true, (146093/1000000)⟩, ⟨156, true, (122297/1000000)⟩, ⟨168, true, (123467/1000000)⟩, ⟨257, true, (133237/1000000)⟩, ⟨27, true, (173399/1000000)⟩, ⟨259, true, (1961/15625)⟩, ⟨78, true, (136467/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 29, [17, 93, 79], ⟨13, true, (4683/15625)⟩⟩, ⟨.polynomial 31, [97, 94, 10], ⟨14, true, (174711/500000)⟩⟩, ⟨.polynomial 32, [97, 9, 75], ⟨48, true, (322467/1000000)⟩⟩, ⟨.polynomial 34, [18, 90, 82], ⟨123, true, (16023/50000)⟩⟩, ⟨.polynomial 62, [29, 51], ⟨15, true, (122781/1000000)⟩⟩, ⟨.polynomial 64, [28, 65], ⟨256, true, (108149/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [75, 94, 101, 11, 4, 34], ⟨147, true, (17827/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [75, 1, 101, 105, 99, 29, 79], ⟨169, true, (121903/1000000)⟩⟩]
def state20 : List Endpoint := [⟨169, true, (121903/1000000)⟩, ⟨147, true, (17827/125000)⟩, ⟨256, true, (108149/1000000)⟩, ⟨15, true, (122781/1000000)⟩, ⟨123, true, (16023/50000)⟩, ⟨48, true, (322467/1000000)⟩, ⟨14, true, (174711/500000)⟩, ⟨13, true, (4683/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [75, 94, 98, 106, 34, 12, 42], ⟨567, true, (36089/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [74, 88, 102, 26, 36, 94, 87], ⟨456, true, (7329/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [74, 0, 104, 106, 7, 39], ⟨68, true, (69131/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [58, 2, 102, 105, 19, 31, 46], ⟨368, true, (29853/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [75, 15, 1, 105, 111, 8, 101], ⟨236, true, (135001/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [74, 92, 100, 0, 19, 61, 85], ⟨569, true, (101521/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [75, 93, 101, 1, 15, 49, 84], ⟨678, true, (104563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [75, 92, 19, 103, 104, 97, 35], ⟨378, true, (121903/1000000)⟩⟩]
def state21 : List Endpoint := [⟨378, true, (121903/1000000)⟩, ⟨678, true, (104563/1000000)⟩, ⟨569, true, (101521/1000000)⟩, ⟨236, true, (135001/1000000)⟩, ⟨368, true, (29853/200000)⟩, ⟨68, true, (69131/500000)⟩, ⟨456, true, (7329/40000)⟩, ⟨567, true, (36089/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨378, true, (121903/1000000)⟩, ⟨678, true, (104563/1000000)⟩, ⟨569, true, (101521/1000000)⟩, ⟨368, true, (29853/200000)⟩, ⟨68, true, (69131/500000)⟩, ⟨456, true, (7329/40000)⟩, ⟨567, true, (36089/250000)⟩, ⟨169, true, (121903/1000000)⟩, ⟨147, true, (17827/125000)⟩, ⟨256, true, (108149/1000000)⟩, ⟨15, true, (122781/1000000)⟩, ⟨123, true, (16023/50000)⟩, ⟨13, true, (4683/15625)⟩, ⟨24, true, (359399/1000000)⟩, ⟨156, true, (122297/1000000)⟩, ⟨259, true, (1961/15625)⟩, ⟨38, true, (119767/1000000)⟩, ⟨146, true, (81711/500000)⟩, ⟨59, true, (95253/1000000)⟩, ⟨248, true, (61451/500000)⟩, ⟨234, true, (125897/1000000)⟩, ⟨346, true, (315997/1000000)⟩, ⟨246, true, (332243/1000000)⟩, ⟨124, true, (708699/1000000)⟩, ⟨58, true, (14067/20000)⟩, ⟨367, true, (129997/1000000)⟩, ⟨267, true, (146243/1000000)⟩, ⟨568, false, (25101/40000)⟩, ⟨346, false, (340077/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (120583/1000000)⟩, ⟨158, false, (41196304473/50000000000)⟩, ⟨149, false, (7171292709/13750000000)⟩, ⟨148, false, (748769/1000000)⟩, ⟨145, false, (139089593587/250000000000)⟩, ⟨138, false, (686896074971/1000000000000)⟩, ⟨134, false, (436249/500000)⟩, ⟨345, false, (139407019757/250000000000)⟩, ⟨129, false, (1132310727/2000000000)⟩, ⟨128, false, (829186455327/1000000000000)⟩, ⟨258, false, (419029229191/500000000000)⟩, ⟨124, false, (436249/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163942810449/250000000000)⟩, ⟨89, false, (876271/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (655772638969/1000000000000)⟩, ⟨35, false, (875801/1000000)⟩, ⟨29, false, (4750467069/8800000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63751/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (110592980243/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (110910406413/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47904863411/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 22, 24, 25, 26, 28, 30, 37, 39, 44, 45, 47, 49, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [42, 17, 69, 22, 20, 11], ⟨236, true, (135449/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [30, 57, 27, 71, 16, 58, 3], ⟨579, true, (9939/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [40, 61, 64, 67, 1, 24, 11], ⟨267, true, (6003/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [41, 62, 65, 68, 64, 20, 17], ⟨167, true, (10963/100000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [32, 60, 29, 69, 67, 64, 18], ⟨157, true, (10441/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [39, 57, 60, 13, 26, 66, 8], ⟨367, true, (131413/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [38, 58, 59, 1, 85, 18, 22], ⟨37, true, (180631/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [34, 8, 60, 13, 31, 11], ⟨78, true, (17211/125000)⟩⟩]
def state22 : List Endpoint := [⟨78, true, (17211/125000)⟩, ⟨37, true, (180631/1000000)⟩, ⟨367, true, (131413/1000000)⟩, ⟨157, true, (10441/62500)⟩, ⟨167, true, (10963/100000)⟩, ⟨267, true, (6003/40000)⟩, ⟨579, true, (9939/100000)⟩, ⟨236, true, (135449/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 43, [31, 47], ⟨249, true, (49723/125000)⟩⟩, ⟨.polynomial 45, [82, 10], ⟨58, true, (704413/1000000)⟩⟩, ⟨.polynomial 46, [66, 6], ⟨124, true, (17737/25000)⟩⟩, ⟨.polynomial 65, [91, 87, 20], ⟨25, true, (294149/1000000)⟩⟩, ⟨.polynomial 48, [5, 89, 77], ⟨34, true, (366631/1000000)⟩⟩, ⟨.polynomial 0, [91, 89, 18], ⟨45, true, (14769/40000)⟩⟩, ⟨.polynomial 49, [91, 6, 69], ⟨48, true, (40461/125000)⟩⟩, ⟨.polynomial 50, [91, 88, 21], ⟨57, true, (82589/250000)⟩⟩]
def state23 : List Endpoint := [⟨57, true, (82589/250000)⟩, ⟨48, true, (40461/125000)⟩, ⟨45, true, (14769/40000)⟩, ⟨34, true, (366631/1000000)⟩, ⟨25, true, (294149/1000000)⟩, ⟨124, true, (17737/25000)⟩, ⟨58, true, (704413/1000000)⟩, ⟨249, true, (49723/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 51, [91, 89, 12], ⟨17, true, (29563/100000)⟩⟩, ⟨.polynomial 52, [16, 86, 78], ⟨123, true, (321449/1000000)⟩⟩, ⟨.polynomial 53, [88, 15, 74], ⟨246, true, (13443/40000)⟩⟩, ⟨.polynomial 54, [88, 87, 26], ⟨129, true, (307903/1000000)⟩⟩, ⟨.polynomial 55, [85, 14, 76], ⟨346, true, (317413/1000000)⟩⟩, ⟨.polynomial 56, [83, 21, 74], ⟨358, true, (307903/1000000)⟩⟩, ⟨.polynomial 57, [30, 77, 74], ⟨148, true, (41077/125000)⟩⟩, ⟨.polynomial 2, [104, 13, 11, 39, 71], ⟨28, true, (4601/40000)⟩⟩]
def state24 : List Endpoint := [⟨28, true, (4601/40000)⟩, ⟨148, true, (41077/125000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨346, true, (317413/1000000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨246, true, (13443/40000)⟩, ⟨123, true, (321449/1000000)⟩, ⟨17, true, (29563/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 3, [11, 100, 103, 102, 70], ⟨36, true, (56991/500000)⟩⟩, ⟨.polynomial 4, [103, 15, 10, 101, 71], ⟨68, true, (13857/100000)⟩⟩, ⟨.polynomial 63, [46, 95, 8, 7, 68], ⟨236, true, (137237/1000000)⟩⟩, ⟨.polynomial 5, [9, 46, 98, 16, 67], ⟨234, true, (127219/1000000)⟩⟩, ⟨.polynomial 6, [10, 6, 99, 91, 64], ⟨235, true, (203983/1000000)⟩⟩, ⟨.polynomial 58, [1, 6, 18, 93, 66], ⟨248, true, (123539/1000000)⟩⟩, ⟨.polynomial 59, [20, 87, 48, 88, 76], ⟨589, true, (107781/1000000)⟩⟩, ⟨.polynomial 60, [41, 0, 21, 85, 63], ⟨59, true, (95571/1000000)⟩⟩]
def state25 : List Endpoint := [⟨59, true, (95571/1000000)⟩, ⟨589, true, (107781/1000000)⟩, ⟨248, true, (123539/1000000)⟩, ⟨235, true, (203983/1000000)⟩, ⟨234, true, (127219/1000000)⟩, ⟨236, true, (137237/1000000)⟩, ⟨68, true, (13857/100000)⟩, ⟨36, true, (56991/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 10, [21, 93, 101, 98, 76], ⟨146, true, (163533/1000000)⟩⟩, ⟨.polynomial 12, [9, 11, 23, 104, 74], ⟨38, true, (120429/1000000)⟩⟩, ⟨.polynomial 13, [24, 35, 8, 87, 61], ⟨78, true, (13791/100000)⟩⟩, ⟨.polynomial 14, [26, 89, 15, 92, 68], ⟨259, true, (62917/500000)⟩⟩, ⟨.polynomial 19, [49, 98, 106, 115, 113, 7, 74], ⟨27, true, (86927/500000)⟩⟩, ⟨.polynomial 23, [9, 32, 26, 99, 19, 96, 74], ⟨257, true, (26849/200000)⟩⟩, ⟨.polynomial 24, [16, 113, 28, 99, 4, 52, 86], ⟨168, true, (124313/1000000)⟩⟩, ⟨.polynomial 61, [29, 46, 8, 114, 7, 0, 84], ⟨156, true, (7687/62500)⟩⟩]
def state26 : List Endpoint := [⟨156, true, (7687/62500)⟩, ⟨168, true, (124313/1000000)⟩, ⟨257, true, (26849/200000)⟩, ⟨27, true, (86927/500000)⟩, ⟨259, true, (62917/500000)⟩, ⟨78, true, (13791/100000)⟩, ⟨38, true, (120429/1000000)⟩, ⟨146, true, (163533/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨156, true, (7687/62500)⟩, ⟨257, true, (26849/200000)⟩, ⟨27, true, (86927/500000)⟩, ⟨259, true, (62917/500000)⟩, ⟨78, true, (13791/100000)⟩, ⟨38, true, (120429/1000000)⟩, ⟨146, true, (163533/1000000)⟩, ⟨59, true, (95571/1000000)⟩, ⟨248, true, (123539/1000000)⟩, ⟨234, true, (127219/1000000)⟩, ⟨236, true, (137237/1000000)⟩, ⟨36, true, (56991/500000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨346, true, (317413/1000000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨246, true, (13443/40000)⟩, ⟨123, true, (321449/1000000)⟩, ⟨17, true, (29563/100000)⟩, ⟨57, true, (82589/250000)⟩, ⟨45, true, (14769/40000)⟩, ⟨124, true, (17737/25000)⟩, ⟨58, true, (704413/1000000)⟩, ⟨367, true, (131413/1000000)⟩, ⟨267, true, (6003/40000)⟩, ⟨579, true, (9939/100000)⟩, ⟨378, true, (121903/1000000)⟩, ⟨568, false, (25101/40000)⟩, ⟨346, false, (340077/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (120583/1000000)⟩, ⟨158, false, (41196304473/50000000000)⟩, ⟨149, false, (7171292709/13750000000)⟩, ⟨148, false, (748769/1000000)⟩, ⟨145, false, (139089593587/250000000000)⟩, ⟨138, false, (686896074971/1000000000000)⟩, ⟨134, false, (436249/500000)⟩, ⟨345, false, (139407019757/250000000000)⟩, ⟨129, false, (1132310727/2000000000)⟩, ⟨128, false, (829186455327/1000000000000)⟩, ⟨258, false, (419029229191/500000000000)⟩, ⟨124, false, (436249/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163942810449/250000000000)⟩, ⟨89, false, (876271/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (655772638969/1000000000000)⟩, ⟨35, false, (875801/1000000)⟩, ⟨29, false, (4750467069/8800000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63751/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (110592980243/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (110910406413/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47904863411/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 18, 19, 20, 21, 22, 23, 24, 26, 29, 30, 34, 37, 38, 40, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 26, [9, 51, 20, 25, 16, 54, 36], ⟨278, true, (2939/20000)⟩⟩, ⟨.polynomial 27, [3, 77, 70], ⟨24, true, (179927/500000)⟩⟩, ⟨.polynomial 29, [13, 76, 62], ⟨13, true, (149991/500000)⟩⟩, ⟨.polynomial 31, [80, 77, 9], ⟨14, true, (349533/1000000)⟩⟩, ⟨.polynomial 32, [80, 8, 58], ⟨48, true, (32391/100000)⟩⟩, ⟨.polynomial 34, [15, 73, 65], ⟨123, true, (323237/1000000)⟩⟩, ⟨.polynomial 62, [23, 35], ⟨15, true, (61553/500000)⟩⟩, ⟨.polynomial 64, [22, 49], ⟨256, true, (27349/250000)⟩⟩]
def state27 : List Endpoint := [⟨256, true, (27349/250000)⟩, ⟨15, true, (61553/500000)⟩, ⟨123, true, (323237/1000000)⟩, ⟨48, true, (32391/100000)⟩, ⟨14, true, (349533/1000000)⟩, ⟨13, true, (149991/500000)⟩, ⟨24, true, (179927/500000)⟩, ⟨278, true, (2939/20000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [58, 77, 84, 10, 4, 28], ⟨147, true, (8921/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [58, 1, 84, 88, 82, 23, 62], ⟨169, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [58, 77, 81, 89, 28, 11, 34], ⟨567, true, (29037/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [57, 71, 85, 22, 30, 77, 70], ⟨456, true, (183267/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [57, 0, 87, 89, 7, 33], ⟨68, true, (693/5000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [42, 2, 85, 88, 18, 25, 38], ⟨368, true, (149863/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [57, 74, 82, 24, 17, 44, 67], ⟨569, true, (1587/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [58, 75, 83, 25, 14, 40, 66], ⟨678, true, (419/4000)⟩⟩]
def state28 : List Endpoint := [⟨678, true, (419/4000)⟩, ⟨569, true, (1587/15625)⟩, ⟨368, true, (149863/1000000)⟩, ⟨68, true, (693/5000)⟩, ⟨456, true, (183267/1000000)⟩, ⟨567, true, (29037/200000)⟩, ⟨169, true, (24393/200000)⟩, ⟨147, true, (8921/62500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [58, 74, 17, 85, 86, 79, 28], ⟨378, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [58, 23, 85, 32, 26, 11], ⟨236, true, (138067/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [46, 73, 41, 87, 21, 74, 3], ⟨579, true, (99449/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [56, 77, 80, 83, 1, 34, 11], ⟨267, true, (75991/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [57, 78, 81, 84, 80, 26, 20], ⟨167, true, (21953/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [48, 76, 43, 85, 83, 80, 21], ⟨157, true, (167533/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [55, 73, 76, 13, 35, 82, 8], ⟨367, true, (2058/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [54, 74, 75, 1, 101, 20, 28], ⟨37, true, (90587/500000)⟩⟩]
def state29 : List Endpoint := [⟨37, true, (90587/500000)⟩, ⟨367, true, (2058/15625)⟩, ⟨157, true, (167533/1000000)⟩, ⟨167, true, (21953/200000)⟩, ⟨267, true, (75991/500000)⟩, ⟨579, true, (99449/1000000)⟩, ⟨236, true, (138067/1000000)⟩, ⟨378, true, (24393/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [50, 8, 76, 13, 45, 11], ⟨78, true, (221/1600)⟩⟩, ⟨.polynomial 43, [45, 63], ⟨249, true, (398223/1000000)⟩⟩, ⟨.polynomial 45, [98, 10], ⟨58, true, (3523/5000)⟩⟩, ⟨.polynomial 46, [82, 6], ⟨124, true, (141923/200000)⟩⟩, ⟨.polynomial 65, [107, 103, 20], ⟨25, true, (73849/250000)⟩⟩, ⟨.polynomial 48, [5, 105, 93], ⟨34, true, (183587/500000)⟩⟩, ⟨.polynomial 0, [107, 105, 18], ⟨45, true, (369267/1000000)⟩⟩, ⟨.polynomial 49, [107, 6, 85], ⟨48, true, (2593/8000)⟩⟩]
def state30 : List Endpoint := [⟨48, true, (2593/8000)⟩, ⟨45, true, (369267/1000000)⟩, ⟨34, true, (183587/500000)⟩, ⟨25, true, (73849/250000)⟩, ⟨124, true, (141923/200000)⟩, ⟨58, true, (3523/5000)⟩, ⟨249, true, (398223/1000000)⟩, ⟨78, true, (221/1600)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨48, true, (2593/8000)⟩, ⟨45, true, (369267/1000000)⟩, ⟨34, true, (183587/500000)⟩, ⟨25, true, (73849/250000)⟩, ⟨124, true, (141923/200000)⟩, ⟨58, true, (3523/5000)⟩, ⟨249, true, (398223/1000000)⟩, ⟨367, true, (2058/15625)⟩, ⟨157, true, (167533/1000000)⟩, ⟨167, true, (21953/200000)⟩, ⟨267, true, (75991/500000)⟩, ⟨579, true, (99449/1000000)⟩, ⟨236, true, (138067/1000000)⟩, ⟨378, true, (24393/200000)⟩, ⟨678, true, (419/4000)⟩, ⟨567, true, (29037/200000)⟩, ⟨169, true, (24393/200000)⟩, ⟨147, true, (8921/62500)⟩, ⟨15, true, (61553/500000)⟩, ⟨24, true, (179927/500000)⟩, ⟨156, true, (7687/62500)⟩, ⟨38, true, (120429/1000000)⟩, ⟨59, true, (95571/1000000)⟩, ⟨248, true, (123539/1000000)⟩, ⟨234, true, (127219/1000000)⟩, ⟨568, false, (25101/40000)⟩, ⟨346, false, (340077/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (120583/1000000)⟩, ⟨158, false, (41196304473/50000000000)⟩, ⟨149, false, (7171292709/13750000000)⟩, ⟨148, false, (748769/1000000)⟩, ⟨145, false, (139089593587/250000000000)⟩, ⟨138, false, (686896074971/1000000000000)⟩, ⟨134, false, (436249/500000)⟩, ⟨345, false, (139407019757/250000000000)⟩, ⟨129, false, (1132310727/2000000000)⟩, ⟨128, false, (829186455327/1000000000000)⟩, ⟨258, false, (419029229191/500000000000)⟩, ⟨124, false, (436249/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163942810449/250000000000)⟩, ⟨89, false, (876271/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (655772638969/1000000000000)⟩, ⟨35, false, (875801/1000000)⟩, ⟨29, false, (4750467069/8800000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63751/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (110592980243/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (110910406413/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47904863411/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 23, 25, 30, 32, 37, 39, 40, 41, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 50, [74, 71, 15], ⟨57, true, (66237/200000)⟩⟩, ⟨.polynomial 51, [74, 72, 10], ⟨17, true, (59153/200000)⟩⟩, ⟨.polynomial 52, [14, 69, 61], ⟨123, true, (324067/1000000)⟩⟩, ⟨.polynomial 53, [71, 13, 57], ⟨246, true, (168991/500000)⟩⟩, ⟨.polynomial 54, [71, 70, 20], ⟨129, true, (61593/200000)⟩⟩, ⟨.polynomial 55, [68, 12, 59], ⟨346, true, (19857/62500)⟩⟩, ⟨.polynomial 56, [66, 19, 57], ⟨358, true, (61593/200000)⟩⟩, ⟨.polynomial 57, [24, 60, 57], ⟨148, true, (10273/31250)⟩⟩]
def state31 : List Endpoint := [⟨148, true, (10273/31250)⟩, ⟨358, true, (61593/200000)⟩, ⟨346, true, (19857/62500)⟩, ⟨129, true, (61593/200000)⟩, ⟨246, true, (168991/500000)⟩, ⟨123, true, (324067/1000000)⟩, ⟨17, true, (59153/200000)⟩, ⟨57, true, (66237/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 2, [87, 13, 11, 29, 54], ⟨28, true, (115439/1000000)⟩⟩, ⟨.polynomial 3, [11, 83, 86, 85, 53], ⟨36, true, (14257/125000)⟩⟩, ⟨.polynomial 4, [86, 15, 10, 84, 54], ⟨68, true, (69327/500000)⟩⟩, ⟨.polynomial 63, [35, 78, 8, 7, 51], ⟨236, true, (27819/200000)⟩⟩, ⟨.polynomial 5, [9, 35, 81, 16, 50], ⟨234, true, (127871/1000000)⟩⟩, ⟨.polynomial 6, [10, 6, 82, 74, 47], ⟨235, true, (102593/500000)⟩⟩, ⟨.polynomial 58, [1, 6, 18, 76, 49], ⟨248, true, (15477/125000)⟩⟩, ⟨.polynomial 59, [20, 70, 37, 71, 59], ⟨589, true, (107849/1000000)⟩⟩]
def state32 : List Endpoint := [⟨589, true, (107849/1000000)⟩, ⟨248, true, (15477/125000)⟩, ⟨235, true, (102593/500000)⟩, ⟨234, true, (127871/1000000)⟩, ⟨236, true, (27819/200000)⟩, ⟨68, true, (69327/500000)⟩, ⟨36, true, (14257/125000)⟩, ⟨28, true, (115439/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 60, [34, 0, 21, 68, 46], ⟨59, true, (19129/200000)⟩⟩, ⟨.polynomial 10, [21, 76, 84, 81, 59], ⟨146, true, (5111/31250)⟩⟩, ⟨.polynomial 12, [9, 11, 23, 87, 57], ⟨38, true, (12061/100000)⟩⟩, ⟨.polynomial 13, [24, 33, 8, 70, 44], ⟨78, true, (34541/250000)⟩⟩, ⟨.polynomial 14, [26, 72, 15, 75, 51], ⟨259, true, (31481/250000)⟩⟩, ⟨.polynomial 19, [40, 81, 89, 98, 96, 7, 57], ⟨27, true, (17413/100000)⟩⟩, ⟨.polynomial 23, [9, 30, 26, 82, 19, 79, 57], ⟨257, true, (134733/1000000)⟩⟩, ⟨.polynomial 24, [16, 96, 28, 82, 4, 43, 69], ⟨168, true, (6223/50000)⟩⟩]
def state33 : List Endpoint := [⟨168, true, (6223/50000)⟩, ⟨257, true, (134733/1000000)⟩, ⟨27, true, (17413/100000)⟩, ⟨259, true, (31481/250000)⟩, ⟨78, true, (34541/250000)⟩, ⟨38, true, (12061/100000)⟩, ⟨146, true, (5111/31250)⟩, ⟨59, true, (19129/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 61, [29, 40, 8, 97, 7, 0, 67], ⟨156, true, (123101/1000000)⟩⟩, ⟨.polynomial 26, [12, 75, 29, 38, 22, 78, 60], ⟨278, true, (18421/125000)⟩⟩, ⟨.polynomial 27, [4, 101, 94], ⟨24, true, (36013/100000)⟩⟩, ⟨.polynomial 29, [17, 100, 86], ⟨13, true, (37507/125000)⟩⟩, ⟨.polynomial 31, [104, 101, 10], ⟨14, true, (21847/62500)⟩⟩, ⟨.polynomial 32, [104, 9, 82], ⟨48, true, (81041/250000)⟩⟩, ⟨.polynomial 34, [18, 97, 89], ⟨123, true, (65019/200000)⟩⟩, ⟨.polynomial 62, [29, 59], ⟨15, true, (123163/1000000)⟩⟩]
def state34 : List Endpoint := [⟨15, true, (123163/1000000)⟩, ⟨123, true, (65019/200000)⟩, ⟨48, true, (81041/250000)⟩, ⟨14, true, (21847/62500)⟩, ⟨13, true, (37507/125000)⟩, ⟨24, true, (36013/100000)⟩, ⟨278, true, (18421/125000)⟩, ⟨156, true, (123101/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 64, [28, 73], ⟨256, true, (110017/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [82, 101, 108, 11, 4, 37], ⟨147, true, (142757/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [82, 1, 108, 112, 106, 29, 86], ⟨169, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [82, 101, 105, 113, 34, 12, 46], ⟨567, true, (2909/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [81, 95, 109, 26, 37, 101, 94], ⟨456, true, (183273/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [81, 0, 111, 113, 7, 42], ⟨68, true, (138659/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [66, 2, 109, 112, 19, 31, 51], ⟨368, true, (150007/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [81, 98, 106, 27, 18, 68, 91], ⟨569, true, (5079/50000)⟩⟩]
def state35 : List Endpoint := [⟨569, true, (5079/50000)⟩, ⟨368, true, (150007/1000000)⟩, ⟨68, true, (138659/1000000)⟩, ⟨456, true, (183273/1000000)⟩, ⟨567, true, (2909/20000)⟩, ⟨169, true, (121973/1000000)⟩, ⟨147, true, (142757/1000000)⟩, ⟨256, true, (110017/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨569, true, (5079/50000)⟩, ⟨368, true, (150007/1000000)⟩, ⟨68, true, (138659/1000000)⟩, ⟨456, true, (183273/1000000)⟩, ⟨567, true, (2909/20000)⟩, ⟨169, true, (121973/1000000)⟩, ⟨147, true, (142757/1000000)⟩, ⟨256, true, (110017/1000000)⟩, ⟨15, true, (123163/1000000)⟩, ⟨123, true, (65019/200000)⟩, ⟨14, true, (21847/62500)⟩, ⟨13, true, (37507/125000)⟩, ⟨24, true, (36013/100000)⟩, ⟨278, true, (18421/125000)⟩, ⟨156, true, (123101/1000000)⟩, ⟨257, true, (134733/1000000)⟩, ⟨259, true, (31481/250000)⟩, ⟨38, true, (12061/100000)⟩, ⟨146, true, (5111/31250)⟩, ⟨59, true, (19129/200000)⟩, ⟨248, true, (15477/125000)⟩, ⟨234, true, (127871/1000000)⟩, ⟨236, true, (27819/200000)⟩, ⟨358, true, (61593/200000)⟩, ⟨346, true, (19857/62500)⟩, ⟨246, true, (168991/500000)⟩, ⟨124, true, (141923/200000)⟩, ⟨58, true, (3523/5000)⟩, ⟨367, true, (2058/15625)⟩, ⟨267, true, (75991/500000)⟩, ⟨378, true, (24393/200000)⟩, ⟨568, false, (25101/40000)⟩, ⟨346, false, (340077/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (120583/1000000)⟩, ⟨158, false, (41196304473/50000000000)⟩, ⟨149, false, (7171292709/13750000000)⟩, ⟨148, false, (748769/1000000)⟩, ⟨145, false, (139089593587/250000000000)⟩, ⟨138, false, (686896074971/1000000000000)⟩, ⟨134, false, (436249/500000)⟩, ⟨345, false, (139407019757/250000000000)⟩, ⟨129, false, (1132310727/2000000000)⟩, ⟨128, false, (829186455327/1000000000000)⟩, ⟨258, false, (419029229191/500000000000)⟩, ⟨124, false, (436249/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163942810449/250000000000)⟩, ⟨89, false, (876271/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (655772638969/1000000000000)⟩, ⟨35, false, (875801/1000000)⟩, ⟨29, false, (4750467069/8800000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63751/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (110592980243/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (110910406413/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47904863411/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 19, 21, 22, 23, 25, 27, 28, 33, 34, 36, 44, 45, 47, 50, 53, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [48, 65, 73, 22, 13, 30, 56], ⟨678, true, (52409/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [48, 64, 16, 75, 76, 69, 24], ⟨378, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [48, 20, 75, 27, 23, 11], ⟨236, true, (69781/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [36, 63, 32, 77, 19, 64, 3], ⟨579, true, (19893/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [46, 67, 70, 73, 1, 29, 11], ⟨267, true, (152963/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [47, 68, 71, 74, 70, 23, 19], ⟨167, true, (54893/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [38, 66, 34, 75, 73, 70, 20], ⟨157, true, (20951/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [45, 63, 66, 13, 31, 72, 8], ⟨367, true, (65889/500000)⟩⟩]
def state36 : List Endpoint := [⟨367, true, (65889/500000)⟩, ⟨157, true, (20951/125000)⟩, ⟨167, true, (54893/500000)⟩, ⟨267, true, (152963/1000000)⟩, ⟨579, true, (19893/200000)⟩, ⟨236, true, (69781/500000)⟩, ⟨378, true, (121973/1000000)⟩, ⟨678, true, (52409/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [44, 64, 65, 1, 91, 19, 25], ⟨37, true, (181323/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [40, 8, 66, 13, 36, 11], ⟨78, true, (138241/1000000)⟩⟩, ⟨.polynomial 43, [36, 53], ⟨249, true, (199149/500000)⟩⟩, ⟨.polynomial 45, [88, 10], ⟨58, true, (176167/250000)⟩⟩, ⟨.polynomial 46, [72, 6], ⟨124, true, (177409/250000)⟩⟩, ⟨.polynomial 65, [97, 93, 20], ⟨25, true, (296017/1000000)⟩⟩, ⟨.polynomial 48, [5, 95, 83], ⟨34, true, (367323/1000000)⟩⟩, ⟨.polynomial 0, [97, 95, 18], ⟨45, true, (369273/1000000)⟩⟩]
def state37 : List Endpoint := [⟨45, true, (369273/1000000)⟩, ⟨34, true, (367323/1000000)⟩, ⟨25, true, (296017/1000000)⟩, ⟨124, true, (177409/250000)⟩, ⟨58, true, (176167/250000)⟩, ⟨249, true, (199149/500000)⟩, ⟨78, true, (138241/1000000)⟩, ⟨37, true, (181323/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 49, [97, 6, 75], ⟨48, true, (324241/1000000)⟩⟩, ⟨.polynomial 50, [97, 94, 21], ⟨57, true, (6629/20000)⟩⟩, ⟨.polynomial 51, [97, 95, 12], ⟨17, true, (147893/500000)⟩⟩, ⟨.polynomial 52, [16, 92, 84], ⟨123, true, (162781/500000)⟩⟩, ⟨.polynomial 53, [94, 15, 80], ⟨246, true, (338963/1000000)⟩⟩, ⟨.polynomial 54, [94, 93, 26], ⟨129, true, (307973/1000000)⟩⟩, ⟨.polynomial 55, [91, 14, 82], ⟨346, true, (158889/500000)⟩⟩, ⟨.polynomial 56, [89, 21, 80], ⟨358, true, (307973/1000000)⟩⟩]
def state38 : List Endpoint := [⟨358, true, (307973/1000000)⟩, ⟨346, true, (158889/500000)⟩, ⟨129, true, (307973/1000000)⟩, ⟨246, true, (338963/1000000)⟩, ⟨123, true, (162781/500000)⟩, ⟨17, true, (147893/500000)⟩, ⟨57, true, (6629/20000)⟩, ⟨48, true, (324241/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 57, [30, 83, 80], ⟨148, true, (328757/1000000)⟩⟩, ⟨.polynomial 2, [110, 13, 11, 42, 77], ⟨28, true, (115593/1000000)⟩⟩, ⟨.polynomial 3, [11, 106, 109, 108, 76], ⟨36, true, (28519/250000)⟩⟩, ⟨.polynomial 4, [109, 15, 10, 107, 77], ⟨68, true, (138679/1000000)⟩⟩, ⟨.polynomial 63, [49, 101, 8, 7, 74], ⟨236, true, (140109/1000000)⟩⟩, ⟨.polynomial 5, [9, 49, 104, 16, 73], ⟨234, true, (25641/200000)⟩⟩, ⟨.polynomial 6, [10, 6, 105, 97, 70], ⟨235, true, (10293/50000)⟩⟩, ⟨.polynomial 7, [41, 105, 112, 18, 86], ⟨147, true, (3569/25000)⟩⟩]
def state39 : List Endpoint := [⟨147, true, (3569/25000)⟩, ⟨235, true, (10293/50000)⟩, ⟨234, true, (25641/200000)⟩, ⟨236, true, (140109/1000000)⟩, ⟨68, true, (138679/1000000)⟩, ⟨36, true, (28519/250000)⟩, ⟨28, true, (115593/1000000)⟩, ⟨148, true, (328757/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨147, true, (3569/25000)⟩, ⟨235, true, (10293/50000)⟩, ⟨234, true, (25641/200000)⟩, ⟨236, true, (140109/1000000)⟩, ⟨68, true, (138679/1000000)⟩, ⟨36, true, (28519/250000)⟩, ⟨28, true, (115593/1000000)⟩, ⟨148, true, (328757/1000000)⟩, ⟨358, true, (307973/1000000)⟩, ⟨346, true, (158889/500000)⟩, ⟨129, true, (307973/1000000)⟩, ⟨246, true, (338963/1000000)⟩, ⟨123, true, (162781/500000)⟩, ⟨17, true, (147893/500000)⟩, ⟨57, true, (6629/20000)⟩, ⟨45, true, (369273/1000000)⟩, ⟨124, true, (177409/250000)⟩, ⟨58, true, (176167/250000)⟩, ⟨249, true, (199149/500000)⟩, ⟨367, true, (65889/500000)⟩, ⟨157, true, (20951/125000)⟩, ⟨267, true, (152963/1000000)⟩, ⟨579, true, (19893/200000)⟩, ⟨378, true, (121973/1000000)⟩, ⟨678, true, (52409/500000)⟩, ⟨169, true, (121973/1000000)⟩, ⟨15, true, (123163/1000000)⟩, ⟨24, true, (36013/100000)⟩, ⟨156, true, (123101/1000000)⟩, ⟨59, true, (19129/200000)⟩, ⟨568, false, (25101/40000)⟩, ⟨346, false, (340077/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (120583/1000000)⟩, ⟨158, false, (41196304473/50000000000)⟩, ⟨149, false, (7171292709/13750000000)⟩, ⟨148, false, (748769/1000000)⟩, ⟨145, false, (139089593587/250000000000)⟩, ⟨138, false, (686896074971/1000000000000)⟩, ⟨134, false, (436249/500000)⟩, ⟨345, false, (139407019757/250000000000)⟩, ⟨129, false, (1132310727/2000000000)⟩, ⟨128, false, (829186455327/1000000000000)⟩, ⟨258, false, (419029229191/500000000000)⟩, ⟨124, false, (436249/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163942810449/250000000000)⟩, ⟨89, false, (876271/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (655772638969/1000000000000)⟩, ⟨35, false, (875801/1000000)⟩, ⟨29, false, (4750467069/8800000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63751/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (110592980243/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (110910406413/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47904863411/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 21, 24, 25, 27, 28, 30, 31, 37, 40, 44, 46, 51, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 58, [2, 7, 16, 67, 40], ⟨248, true, (30987/250000)⟩⟩, ⟨.polynomial 59, [18, 61, 30, 62, 50], ⟨589, true, (26967/250000)⟩⟩, ⟨.polynomial 60, [28, 0, 19, 59, 37], ⟨59, true, (95663/1000000)⟩⟩, ⟨.polynomial 10, [19, 67, 75, 72, 50], ⟨146, true, (32711/200000)⟩⟩, ⟨.polynomial 12, [10, 12, 21, 78, 48], ⟨38, true, (30169/250000)⟩⟩, ⟨.polynomial 13, [22, 29, 9, 61, 35], ⟨78, true, (27651/200000)⟩⟩, ⟨.polynomial 14, [24, 63, 16, 66, 42], ⟨259, true, (62969/500000)⟩⟩, ⟨.polynomial 19, [34, 72, 80, 89, 87, 8, 48], ⟨27, true, (174289/1000000)⟩⟩]
def state40 : List Endpoint := [⟨27, true, (174289/1000000)⟩, ⟨259, true, (62969/500000)⟩, ⟨78, true, (27651/200000)⟩, ⟨38, true, (30169/250000)⟩, ⟨146, true, (32711/200000)⟩, ⟨59, true, (95663/1000000)⟩, ⟨589, true, (26967/250000)⟩, ⟨248, true, (30987/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 23, [10, 28, 24, 73, 20, 70, 48], ⟨257, true, (13497/100000)⟩⟩, ⟨.polynomial 24, [17, 87, 26, 73, 4, 37, 60], ⟨168, true, (31123/250000)⟩⟩, ⟨.polynomial 61, [27, 35, 8, 88, 7, 0, 58], ⟨156, true, (197/1600)⟩⟩, ⟨.polynomial 26, [13, 66, 27, 34, 23, 69, 51], ⟨278, true, (36893/250000)⟩⟩, ⟨.polynomial 27, [4, 92, 85], ⟨24, true, (360289/1000000)⟩⟩, ⟨.polynomial 29, [18, 91, 77], ⟨13, true, (75019/250000)⟩⟩, ⟨.polynomial 31, [95, 92, 10], ⟨14, true, (69911/200000)⟩⟩, ⟨.polynomial 32, [95, 9, 73], ⟨48, true, (64851/200000)⟩⟩]
def state41 : List Endpoint := [⟨48, true, (64851/200000)⟩, ⟨14, true, (69911/200000)⟩, ⟨13, true, (75019/250000)⟩, ⟨24, true, (360289/1000000)⟩, ⟨278, true, (36893/250000)⟩, ⟨156, true, (197/1600)⟩, ⟨168, true, (31123/250000)⟩, ⟨257, true, (13497/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 34, [19, 88, 80], ⟨123, true, (326109/1000000)⟩⟩, ⟨.polynomial 66, [90, 8, 79], ⟨245, true, (32097/100000)⟩⟩, ⟨.polynomial 67, [18, 76, 73], ⟨148, true, (8219/25000)⟩⟩, ⟨.polynomial 62, [32, 52], ⟨15, true, (123171/1000000)⟩⟩, ⟨.polynomial 64, [31, 66], ⟨256, true, (1724/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [75, 94, 101, 13, 36, 3], ⟨457, true, (11629/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [75, 1, 101, 105, 99, 32, 79], ⟨169, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [75, 94, 98, 106, 37, 14, 45], ⟨567, true, (145547/1000000)⟩⟩]
def state42 : List Endpoint := [⟨567, true, (145547/1000000)⟩, ⟨169, true, (60987/500000)⟩, ⟨457, true, (11629/125000)⟩, ⟨256, true, (1724/15625)⟩, ⟨15, true, (123171/1000000)⟩, ⟨148, true, (8219/25000)⟩, ⟨245, true, (32097/100000)⟩, ⟨123, true, (326109/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [74, 88, 102, 29, 39, 94, 87], ⟨456, true, (91637/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [74, 0, 104, 106, 9, 42], ⟨68, true, (3467/25000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [59, 2, 102, 105, 21, 34, 49], ⟨368, true, (75027/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [74, 91, 99, 30, 20, 61, 84], ⟨569, true, (50791/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [75, 92, 100, 31, 16, 51, 83], ⟨678, true, (6553/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [75, 7, 20, 102, 103, 96, 37], ⟨378, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [75, 26, 102, 41, 32, 13], ⟨236, true, (140357/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [63, 90, 52, 104, 24, 91, 3], ⟨579, true, (99467/1000000)⟩⟩]
def state43 : List Endpoint := [⟨579, true, (99467/1000000)⟩, ⟨236, true, (140357/1000000)⟩, ⟨378, true, (60987/500000)⟩, ⟨678, true, (6553/62500)⟩, ⟨569, true, (50791/500000)⟩, ⟨368, true, (75027/500000)⟩, ⟨68, true, (3467/25000)⟩, ⟨456, true, (91637/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨579, true, (99467/1000000)⟩, ⟨236, true, (140357/1000000)⟩, ⟨378, true, (60987/500000)⟩, ⟨678, true, (6553/62500)⟩, ⟨368, true, (75027/500000)⟩, ⟨68, true, (3467/25000)⟩, ⟨456, true, (91637/500000)⟩, ⟨567, true, (145547/1000000)⟩, ⟨169, true, (60987/500000)⟩, ⟨457, true, (11629/125000)⟩, ⟨256, true, (1724/15625)⟩, ⟨15, true, (123171/1000000)⟩, ⟨148, true, (8219/25000)⟩, ⟨14, true, (69911/200000)⟩, ⟨13, true, (75019/250000)⟩, ⟨24, true, (360289/1000000)⟩, ⟨156, true, (197/1600)⟩, ⟨257, true, (13497/100000)⟩, ⟨38, true, (30169/250000)⟩, ⟨146, true, (32711/200000)⟩, ⟨59, true, (95663/1000000)⟩, ⟨248, true, (30987/250000)⟩, ⟨147, true, (3569/25000)⟩, ⟨234, true, (25641/200000)⟩, ⟨346, true, (158889/500000)⟩, ⟨246, true, (338963/1000000)⟩, ⟨124, true, (177409/250000)⟩, ⟨58, true, (176167/250000)⟩, ⟨367, true, (65889/500000)⟩, ⟨568, false, (25101/40000)⟩, ⟨346, false, (340077/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨158, false, (41196304473/50000000000)⟩, ⟨149, false, (7171292709/13750000000)⟩, ⟨148, false, (748769/1000000)⟩, ⟨145, false, (139089593587/250000000000)⟩, ⟨138, false, (686896074971/1000000000000)⟩, ⟨134, false, (436249/500000)⟩, ⟨345, false, (139407019757/250000000000)⟩, ⟨129, false, (1132310727/2000000000)⟩, ⟨128, false, (829186455327/1000000000000)⟩, ⟨258, false, (419029229191/500000000000)⟩, ⟨124, false, (436249/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163942810449/250000000000)⟩, ⟨89, false, (876271/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (655772638969/1000000000000)⟩, ⟨35, false, (875801/1000000)⟩, ⟨29, false, (4750467069/8800000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (63751/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (110592980243/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (110910406413/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47904863411/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 21, 23, 27, 28, 29, 31, 32, 34, 41, 43, 48, 49, 51, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [39, 9, 61, 64, 1, 25, 10], ⟨267, true, (76737/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [40, 10, 62, 65, 61, 20, 17], ⟨167, true, (109791/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [32, 58, 30, 66, 64, 61, 18], ⟨157, true, (20953/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [38, 55, 58, 25, 27, 63, 7], ⟨367, true, (32949/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [37, 56, 57, 1, 80, 18, 22], ⟨37, true, (2834/15625)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [34, 8, 58, 12, 32, 10], ⟨78, true, (138289/1000000)⟩⟩, ⟨.polynomial 43, [32, 46], ⟨249, true, (39831/100000)⟩⟩, ⟨.polynomial 45, [78, 10], ⟨58, true, (352349/500000)⟩⟩]
def state44 : List Endpoint := [⟨58, true, (352349/500000)⟩, ⟨249, true, (39831/100000)⟩, ⟨78, true, (138289/1000000)⟩, ⟨37, true, (2834/15625)⟩, ⟨367, true, (32949/250000)⟩, ⟨157, true, (20953/125000)⟩, ⟨167, true, (109791/1000000)⟩, ⟨267, true, (76737/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 46, [64, 6], ⟨124, true, (709641/1000000)⟩⟩, ⟨.polynomial 65, [86, 82, 19], ⟨25, true, (18521/62500)⟩⟩, ⟨.polynomial 48, [5, 84, 74], ⟨34, true, (22961/62500)⟩⟩, ⟨.polynomial 0, [86, 84, 17], ⟨45, true, (184637/500000)⟩⟩, ⟨.polynomial 49, [86, 6, 67], ⟨48, true, (324289/1000000)⟩⟩, ⟨.polynomial 50, [86, 84, 20], ⟨57, true, (331547/1000000)⟩⟩, ⟨.polynomial 51, [86, 85, 12], ⟨17, true, (295791/1000000)⟩⟩, ⟨.polynomial 52, [16, 82, 75], ⟨123, true, (326357/1000000)⟩⟩]
def state45 : List Endpoint := [⟨123, true, (326357/1000000)⟩, ⟨17, true, (295791/1000000)⟩, ⟨57, true, (331547/1000000)⟩, ⟨48, true, (324289/1000000)⟩, ⟨45, true, (184637/500000)⟩, ⟨34, true, (22961/62500)⟩, ⟨25, true, (18521/62500)⟩, ⟨124, true, (709641/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 68, [84, 33, 25], ⟨245, true, (160501/500000)⟩⟩, ⟨.polynomial 53, [85, 16, 73], ⟨246, true, (169737/500000)⟩⟩, ⟨.polynomial 54, [85, 84, 26], ⟨129, true, (153987/500000)⟩⟩, ⟨.polynomial 69, [83, 80, 28], ⟨345, true, (34879/125000)⟩⟩, ⟨.polynomial 55, [84, 16, 76], ⟨346, true, (79449/250000)⟩⟩, ⟨.polynomial 56, [82, 23, 74], ⟨358, true, (153987/500000)⟩⟩, ⟨.polynomial 2, [100, 14, 12, 40, 71], ⟨28, true, (57831/500000)⟩⟩, ⟨.polynomial 3, [12, 96, 99, 98, 70], ⟨36, true, (114083/1000000)⟩⟩]
def state46 : List Endpoint := [⟨36, true, (114083/1000000)⟩, ⟨28, true, (57831/500000)⟩, ⟨358, true, (153987/500000)⟩, ⟨346, true, (79449/250000)⟩, ⟨345, true, (34879/125000)⟩, ⟨129, true, (153987/500000)⟩, ⟨246, true, (169737/500000)⟩, ⟨245, true, (160501/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 4, [99, 16, 11, 97, 71], ⟨68, true, (138689/1000000)⟩⟩, ⟨.polynomial 63, [48, 92, 9, 7, 68], ⟨236, true, (28129/200000)⟩⟩, ⟨.polynomial 5, [10, 47, 95, 17, 67], ⟨234, true, (16047/125000)⟩⟩, ⟨.polynomial 6, [11, 5, 96, 89, 64], ⟨235, true, (206217/1000000)⟩⟩, ⟨.polynomial 70, [16, 96, 102, 11, 79], ⟨457, true, (93037/1000000)⟩⟩, ⟨.polynomial 7, [42, 97, 103, 20, 80], ⟨147, true, (142761/1000000)⟩⟩, ⟨.polynomial 58, [3, 42, 21, 93, 68], ⟨248, true, (124013/1000000)⟩⟩, ⟨.polynomial 59, [23, 88, 51, 89, 78], ⟨589, true, (53937/500000)⟩⟩]
def state47 : List Endpoint := [⟨589, true, (53937/500000)⟩, ⟨248, true, (124013/1000000)⟩, ⟨147, true, (142761/1000000)⟩, ⟨457, true, (93037/1000000)⟩, ⟨235, true, (206217/1000000)⟩, ⟨234, true, (16047/125000)⟩, ⟨236, true, (28129/200000)⟩, ⟨68, true, (138689/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 60, [43, 0, 24, 86, 65], ⟨59, true, (23917/250000)⟩⟩, ⟨.polynomial 8, [13, 87, 95, 90, 69], ⟨359, true, (30147/250000)⟩⟩, ⟨.polynomial 12, [11, 12, 26, 103, 76], ⟨38, true, (1886/15625)⟩⟩, ⟨.polynomial 13, [27, 38, 10, 88, 64], ⟨78, true, (17287/125000)⟩⟩, ⟨.polynomial 14, [29, 90, 17, 93, 70], ⟨259, true, (125941/1000000)⟩⟩, ⟨.polynomial 19, [52, 98, 105, 113, 111, 9, 76], ⟨27, true, (279/1600)⟩⟩, ⟨.polynomial 23, [11, 35, 29, 99, 22, 9, 76], ⟨257, true, (2111/15625)⟩⟩, ⟨.polynomial 24, [17, 111, 31, 99, 4, 55, 88], ⟨168, true, (124503/1000000)⟩⟩]
def state48 : List Endpoint := [⟨168, true, (124503/1000000)⟩, ⟨257, true, (2111/15625)⟩, ⟨27, true, (279/1600)⟩, ⟨259, true, (125941/1000000)⟩, ⟨78, true, (17287/125000)⟩, ⟨38, true, (1886/15625)⟩, ⟨359, true, (30147/250000)⟩, ⟨59, true, (23917/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨168, true, (124503/1000000)⟩, ⟨257, true, (2111/15625)⟩, ⟨27, true, (279/1600)⟩, ⟨259, true, (125941/1000000)⟩, ⟨78, true, (17287/125000)⟩, ⟨38, true, (1886/15625)⟩, ⟨359, true, (30147/250000)⟩, ⟨59, true, (23917/250000)⟩, ⟨589, true, (53937/500000)⟩, ⟨248, true, (124013/1000000)⟩, ⟨147, true, (142761/1000000)⟩, ⟨457, true, (93037/1000000)⟩, ⟨234, true, (16047/125000)⟩, ⟨236, true, (28129/200000)⟩, ⟨36, true, (114083/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨346, true, (79449/250000)⟩, ⟨129, true, (153987/500000)⟩, ⟨246, true, (169737/500000)⟩, ⟨123, true, (326357/1000000)⟩, ⟨17, true, (295791/1000000)⟩, ⟨57, true, (331547/1000000)⟩, ⟨45, true, (184637/500000)⟩, ⟨124, true, (709641/1000000)⟩, ⟨58, true, (352349/500000)⟩, ⟨367, true, (32949/250000)⟩, ⟨267, true, (76737/500000)⟩, ⟨579, true, (99467/1000000)⟩, ⟨378, true, (60987/500000)⟩, ⟨169, true, (60987/500000)⟩, ⟨146, true, (32711/200000)⟩, ⟨568, false, (25101/40000)⟩, ⟨346, false, (340077/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨158, false, (41196304473/50000000000)⟩, ⟨148, false, (748769/1000000)⟩, ⟨138, false, (686896074971/1000000000000)⟩, ⟨134, false, (436249/500000)⟩, ⟨345, false, (139407019757/250000000000)⟩, ⟨128, false, (829186455327/1000000000000)⟩, ⟨258, false, (419029229191/500000000000)⟩, ⟨124, false, (436249/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163942810449/250000000000)⟩, ⟨89, false, (876271/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (655772638969/1000000000000)⟩, ⟨35, false, (875801/1000000)⟩, ⟨29, false, (4750467069/8800000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (63751/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (110592980243/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (110910406413/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47904863411/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 21, 22, 24, 25, 26, 28, 31, 32, 36, 39, 40, 42, 48, 59, 69, 70, 71, 72, 73, 75, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 61, [24, 29, 8, 71, 7, 0, 45], ⟨156, true, (123133/1000000)⟩⟩, ⟨.polynomial 26, [13, 52, 24, 29, 20, 55, 39], ⟨278, true, (147677/1000000)⟩⟩, ⟨.polynomial 27, [4, 75, 69], ⟨24, true, (2883/8000)⟩⟩, ⟨.polynomial 29, [17, 74, 62], ⟨13, true, (300083/1000000)⟩⟩, ⟨.polynomial 32, [77, 8, 58], ⟨48, true, (40537/125000)⟩⟩, ⟨.polynomial 34, [18, 71, 64], ⟨123, true, (65329/200000)⟩⟩, ⟨.polynomial 66, [73, 7, 17], ⟨245, true, (321141/1000000)⟩⟩, ⟨.polynomial 71, [70, 67, 18], ⟨345, true, (279037/1000000)⟩⟩]
def state49 : List Endpoint := [⟨345, true, (279037/1000000)⟩, ⟨245, true, (321141/1000000)⟩, ⟨123, true, (65329/200000)⟩, ⟨48, true, (40537/125000)⟩, ⟨13, true, (300083/1000000)⟩, ⟨24, true, (2883/8000)⟩, ⟨278, true, (147677/1000000)⟩, ⟨156, true, (123133/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 67, [18, 62, 59], ⟨148, true, (328761/1000000)⟩⟩, ⟨.polynomial 62, [29, 43], ⟨15, true, (123173/1000000)⟩⟩, ⟨.polynomial 64, [28, 53], ⟨256, true, (110503/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [61, 78, 84, 13, 33, 4], ⟨457, true, (18611/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [61, 77, 81, 88, 33, 13, 39], ⟨567, true, (36397/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [60, 72, 84, 27, 35, 5, 71], ⟨456, true, (183279/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [60, 0, 86, 88, 9, 38], ⟨68, true, (13869/100000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [49, 2, 85, 87, 20, 30, 43], ⟨368, true, (75037/500000)⟩⟩]
def state50 : List Endpoint := [⟨368, true, (75037/500000)⟩, ⟨68, true, (13869/100000)⟩, ⟨456, true, (183279/1000000)⟩, ⟨567, true, (36397/250000)⟩, ⟨457, true, (18611/200000)⟩, ⟨256, true, (110503/1000000)⟩, ⟨15, true, (123173/1000000)⟩, ⟨148, true, (328761/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [60, 75, 82, 29, 19, 22, 69], ⟨569, true, (6349/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [61, 76, 83, 30, 15, 45, 68], ⟨678, true, (104863/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [60, 48, 84, 36, 30, 12], ⟨236, true, (5631/40000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [52, 74, 45, 86, 22, 75, 2], ⟨579, true, (24867/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [59, 8, 80, 83, 1, 38, 9], ⟨267, true, (153741/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [60, 9, 81, 84, 80, 51, 20], ⟨167, true, (3431/31250)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [54, 77, 47, 85, 83, 80, 21], ⟨157, true, (16763/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [59, 74, 77, 33, 39, 82, 7], ⟨367, true, (65901/500000)⟩⟩]
def state51 : List Endpoint := [⟨367, true, (65901/500000)⟩, ⟨157, true, (16763/100000)⟩, ⟨167, true, (3431/31250)⟩, ⟨267, true, (153741/1000000)⟩, ⟨579, true, (24867/250000)⟩, ⟨236, true, (5631/40000)⟩, ⟨678, true, (104863/1000000)⟩, ⟨569, true, (6349/62500)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [59, 75, 76, 1, 99, 20, 29], ⟨37, true, (181399/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [56, 7, 77, 12, 49, 10], ⟨78, true, (138313/1000000)⟩⟩, ⟨.polynomial 45, [96, 8], ⟨58, true, (704713/1000000)⟩⟩, ⟨.polynomial 46, [82, 5], ⟨124, true, (354821/500000)⟩⟩, ⟨.polynomial 65, [104, 100, 17], ⟨25, true, (296503/1000000)⟩⟩, ⟨.polynomial 48, [4, 102, 92], ⟨34, true, (367399/1000000)⟩⟩, ⟨.polynomial 0, [104, 102, 16], ⟨45, true, (369279/1000000)⟩⟩, ⟨.polynomial 49, [104, 5, 85], ⟨48, true, (324313/1000000)⟩⟩]
def state52 : List Endpoint := [⟨48, true, (324313/1000000)⟩, ⟨45, true, (369279/1000000)⟩, ⟨34, true, (367399/1000000)⟩, ⟨25, true, (296503/1000000)⟩, ⟨124, true, (354821/500000)⟩, ⟨58, true, (704713/1000000)⟩, ⟨78, true, (138313/1000000)⟩, ⟨37, true, (181399/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨48, true, (324313/1000000)⟩, ⟨45, true, (369279/1000000)⟩, ⟨34, true, (367399/1000000)⟩, ⟨25, true, (296503/1000000)⟩, ⟨124, true, (354821/500000)⟩, ⟨58, true, (704713/1000000)⟩, ⟨367, true, (65901/500000)⟩, ⟨157, true, (16763/100000)⟩, ⟨167, true, (3431/31250)⟩, ⟨267, true, (153741/1000000)⟩, ⟨579, true, (24867/250000)⟩, ⟨236, true, (5631/40000)⟩, ⟨678, true, (104863/1000000)⟩, ⟨567, true, (36397/250000)⟩, ⟨457, true, (18611/200000)⟩, ⟨15, true, (123173/1000000)⟩, ⟨148, true, (328761/1000000)⟩, ⟨24, true, (2883/8000)⟩, ⟨156, true, (123133/1000000)⟩, ⟨257, true, (2111/15625)⟩, ⟨38, true, (1886/15625)⟩, ⟨59, true, (23917/250000)⟩, ⟨248, true, (124013/1000000)⟩, ⟨147, true, (142761/1000000)⟩, ⟨234, true, (16047/125000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨169, true, (60987/500000)⟩, ⟨568, false, (25101/40000)⟩, ⟨346, false, (340077/500000)⟩, ⟨57, false, (597/1000)⟩, ⟨158, false, (41196304473/50000000000)⟩, ⟨148, false, (748769/1000000)⟩, ⟨138, false, (686896074971/1000000000000)⟩, ⟨134, false, (436249/500000)⟩, ⟨345, false, (139407019757/250000000000)⟩, ⟨128, false, (829186455327/1000000000000)⟩, ⟨258, false, (419029229191/500000000000)⟩, ⟨124, false, (436249/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163942810449/250000000000)⟩, ⟨89, false, (876271/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (655772638969/1000000000000)⟩, ⟨35, false, (875801/1000000)⟩, ⟨29, false, (4750467069/8800000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (63751/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (110592980243/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (110910406413/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47904863411/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 19, 20, 22, 23, 29, 31, 33, 37, 39, 41, 42, 44, 47, 49, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 50, [69, 67, 13], ⟨57, true, (82897/250000)⟩⟩, ⟨.polynomial 51, [69, 68, 9], ⟨17, true, (18487/62500)⟩⟩, ⟨.polynomial 52, [13, 65, 58], ⟨123, true, (13071/40000)⟩⟩, ⟨.polynomial 68, [67, 22, 17], ⟨245, true, (321159/1000000)⟩⟩, ⟨.polynomial 53, [68, 13, 56], ⟨246, true, (339741/1000000)⟩⟩, ⟨.polynomial 55, [65, 11, 57], ⟨346, true, (158901/500000)⟩⟩, ⟨.polynomial 2, [80, 11, 9, 26, 51], ⟨28, true, (7231/62500)⟩⟩, ⟨.polynomial 3, [9, 76, 79, 78, 50], ⟨36, true, (57043/500000)⟩⟩]
def state53 : List Endpoint := [⟨36, true, (57043/500000)⟩, ⟨28, true, (7231/62500)⟩, ⟨346, true, (158901/500000)⟩, ⟨246, true, (339741/1000000)⟩, ⟨245, true, (321159/1000000)⟩, ⟨123, true, (13071/40000)⟩, ⟨17, true, (18487/62500)⟩, ⟨57, true, (82897/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 4, [79, 13, 8, 77, 51], ⟨68, true, (69347/500000)⟩⟩, ⟨.polynomial 63, [33, 72, 6, 4, 48], ⟨236, true, (70463/500000)⟩⟩, ⟨.polynomial 5, [7, 32, 75, 14, 47], ⟨234, true, (8029/62500)⟩⟩, ⟨.polynomial 6, [8, 36, 76, 69, 45], ⟨235, true, (41281/200000)⟩⟩, ⟨.polynomial 70, [13, 76, 82, 8, 59], ⟨457, true, (93059/1000000)⟩⟩, ⟨.polynomial 58, [2, 29, 17, 72, 48], ⟨248, true, (62023/500000)⟩⟩, ⟨.polynomial 59, [19, 67, 35, 68, 57], ⟨589, true, (107877/1000000)⟩⟩, ⟨.polynomial 60, [30, 0, 20, 65, 47], ⟨59, true, (95671/1000000)⟩⟩]
def state54 : List Endpoint := [⟨59, true, (95671/1000000)⟩, ⟨589, true, (107877/1000000)⟩, ⟨248, true, (62023/500000)⟩, ⟨457, true, (93059/1000000)⟩, ⟨235, true, (41281/200000)⟩, ⟨234, true, (8029/62500)⟩, ⟨236, true, (70463/500000)⟩, ⟨68, true, (69347/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 10, [20, 72, 79, 77, 57], ⟨146, true, (40889/250000)⟩⟩, ⟨.polynomial 12, [10, 42, 22, 82, 55], ⟨38, true, (120719/1000000)⟩⟩, ⟨.polynomial 13, [23, 30, 9, 67, 47], ⟨78, true, (34579/250000)⟩⟩, ⟨.polynomial 19, [36, 76, 83, 91, 89, 7, 55], ⟨27, true, (174421/1000000)⟩⟩, ⟨.polynomial 23, [9, 27, 24, 77, 17, 7, 55], ⟨257, true, (5407/40000)⟩⟩, ⟨.polynomial 24, [46, 89, 26, 77, 3, 39, 66], ⟨168, true, (31127/250000)⟩⟩, ⟨.polynomial 61, [27, 50, 7, 90, 6, 0, 64], ⟨156, true, (1924/15625)⟩⟩, ⟨.polynomial 26, [12, 71, 27, 50, 20, 74, 58], ⟨278, true, (147731/1000000)⟩⟩]
def state55 : List Endpoint := [⟨278, true, (147731/1000000)⟩, ⟨156, true, (1924/15625)⟩, ⟨168, true, (31127/250000)⟩, ⟨257, true, (5407/40000)⟩, ⟨27, true, (174421/1000000)⟩, ⟨78, true, (34579/250000)⟩, ⟨38, true, (120719/1000000)⟩, ⟨146, true, (40889/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 27, [4, 94, 88], ⟨24, true, (360421/1000000)⟩⟩, ⟨.polynomial 29, [17, 93, 81], ⟨13, true, (150043/500000)⟩⟩, ⟨.polynomial 32, [96, 7, 77], ⟨48, true, (81079/250000)⟩⟩, ⟨.polynomial 34, [17, 90, 83], ⟨123, true, (163463/500000)⟩⟩, ⟨.polynomial 66, [92, 7, 15], ⟨245, true, (160617/500000)⟩⟩, ⟨.polynomial 71, [89, 86, 16], ⟨345, true, (279059/1000000)⟩⟩, ⟨.polynomial 62, [28, 61], ⟨15, true, (61587/500000)⟩⟩, ⟨.polynomial 64, [26, 71], ⟨256, true, (11059/100000)⟩⟩]
def state56 : List Endpoint := [⟨256, true, (11059/100000)⟩, ⟨15, true, (61587/500000)⟩, ⟨345, true, (279059/1000000)⟩, ⟨245, true, (160617/500000)⟩, ⟨123, true, (163463/500000)⟩, ⟨48, true, (81079/250000)⟩, ⟨13, true, (150043/500000)⟩, ⟨24, true, (360421/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [79, 96, 102, 12, 33, 3], ⟨457, true, (93069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [79, 95, 99, 106, 32, 12, 43], ⟨567, true, (18201/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [78, 90, 102, 26, 35, 4, 89], ⟨456, true, (183283/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [78, 0, 104, 106, 8, 40], ⟨68, true, (27739/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,8, false⟩, [67, 2, 103, 105, 18, 61, 63], ⟨368, true, (37521/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [78, 93, 100, 27, 13, 64, 85], ⟨678, true, (10487/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [77, 21, 101, 33, 27, 10], ⟨236, true, (70497/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [75, 6, 96, 99, 0, 34, 7], ⟨267, true, (153881/1000000)⟩⟩]
def state57 : List Endpoint := [⟨267, true, (153881/1000000)⟩, ⟨236, true, (70497/500000)⟩, ⟨678, true, (10487/100000)⟩, ⟨368, true, (37521/250000)⟩, ⟨68, true, (27739/200000)⟩, ⟨456, true, (183283/1000000)⟩, ⟨567, true, (18201/125000)⟩, ⟨457, true, (93069/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨267, true, (153881/1000000)⟩, ⟨236, true, (70497/500000)⟩, ⟨678, true, (10487/100000)⟩, ⟨368, true, (37521/250000)⟩, ⟨68, true, (27739/200000)⟩, ⟨456, true, (183283/1000000)⟩, ⟨567, true, (18201/125000)⟩, ⟨457, true, (93069/1000000)⟩, ⟨256, true, (11059/100000)⟩, ⟨15, true, (61587/500000)⟩, ⟨13, true, (150043/500000)⟩, ⟨24, true, (360421/1000000)⟩, ⟨156, true, (1924/15625)⟩, ⟨257, true, (5407/40000)⟩, ⟨38, true, (120719/1000000)⟩, ⟨146, true, (40889/250000)⟩, ⟨59, true, (95671/1000000)⟩, ⟨248, true, (62023/500000)⟩, ⟨234, true, (8029/62500)⟩, ⟨346, true, (158901/500000)⟩, ⟨58, true, (704713/1000000)⟩, ⟨367, true, (65901/500000)⟩, ⟨579, true, (24867/250000)⟩, ⟨148, true, (328761/1000000)⟩, ⟨147, true, (142761/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨169, true, (60987/500000)⟩, ⟨568, false, (25101/40000)⟩, ⟨346, false, (340077/500000)⟩, ⟨158, false, (41196304473/50000000000)⟩, ⟨148, false, (748769/1000000)⟩, ⟨138, false, (686896074971/1000000000000)⟩, ⟨134, false, (436249/500000)⟩, ⟨345, false, (139407019757/250000000000)⟩, ⟨128, false, (829186455327/1000000000000)⟩, ⟨258, false, (419029229191/500000000000)⟩, ⟨124, false, (436249/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163942810449/250000000000)⟩, ⟨89, false, (876271/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (655772638969/1000000000000)⟩, ⟨35, false, (875801/1000000)⟩, ⟨29, false, (4750467069/8800000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (63751/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (110592980243/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (47904863411/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 17, 19, 22, 23, 24, 26, 29, 34, 45, 46, 50, 56, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [35, 7, 56, 59, 55, 15, 12], ⟨167, true, (109793/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [31, 52, 22, 60, 58, 55, 13], ⟨157, true, (10477/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [34, 49, 52, 26, 21, 57, 5], ⟨367, true, (32951/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [34, 50, 51, 1, 73, 13, 17], ⟨37, true, (181411/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [33, 6, 52, 10, 24, 8], ⟨78, true, (34581/250000)⟩⟩, ⟨.polynomial 45, [70, 7], ⟨58, true, (8809/12500)⟩⟩, ⟨.polynomial 46, [57, 5], ⟨124, true, (709643/1000000)⟩⟩, ⟨.polynomial 65, [78, 74, 15], ⟨25, true, (29659/100000)⟩⟩]
def state58 : List Endpoint := [⟨25, true, (29659/100000)⟩, ⟨124, true, (709643/1000000)⟩, ⟨58, true, (8809/12500)⟩, ⟨78, true, (34581/250000)⟩, ⟨37, true, (181411/1000000)⟩, ⟨367, true, (32951/250000)⟩, ⟨157, true, (10477/62500)⟩, ⟨167, true, (109793/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 48, [4, 76, 67], ⟨34, true, (367411/1000000)⟩⟩, ⟨.polynomial 0, [78, 76, 14], ⟨45, true, (369283/1000000)⟩⟩, ⟨.polynomial 49, [78, 5, 60], ⟨48, true, (81081/250000)⟩⟩, ⟨.polynomial 50, [78, 76, 17], ⟨57, true, (41451/125000)⟩⟩, ⟨.polynomial 52, [13, 73, 67], ⟨123, true, (163497/500000)⟩⟩, ⟨.polynomial 68, [75, 26, 20], ⟨245, true, (80311/250000)⟩⟩, ⟨.polynomial 53, [76, 14, 65], ⟨246, true, (339881/1000000)⟩⟩, ⟨.polynomial 2, [87, 9, 7, 29, 59], ⟨28, true, (57857/500000)⟩⟩]
def state59 : List Endpoint := [⟨28, true, (57857/500000)⟩, ⟨246, true, (339881/1000000)⟩, ⟨245, true, (80311/250000)⟩, ⟨123, true, (163497/500000)⟩, ⟨57, true, (41451/125000)⟩, ⟨48, true, (81081/250000)⟩, ⟨45, true, (369283/1000000)⟩, ⟨34, true, (367411/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 3, [7, 83, 86, 85, 58], ⟨36, true, (14261/125000)⟩⟩, ⟨.polynomial 4, [86, 11, 6, 84, 59], ⟨68, true, (138697/1000000)⟩⟩, ⟨.polynomial 63, [36, 79, 5, 3, 56], ⟨236, true, (141073/1000000)⟩⟩, ⟨.polynomial 5, [6, 36, 82, 12, 55], ⟨234, true, (12851/100000)⟩⟩, ⟨.polynomial 6, [7, 45, 83, 77, 53], ⟨235, true, (206503/1000000)⟩⟩, ⟨.polynomial 70, [11, 83, 89, 7, 67], ⟨457, true, (93071/1000000)⟩⟩, ⟨.polynomial 58, [2, 45, 15, 80, 56], ⟨248, true, (3877/31250)⟩⟩, ⟨.polynomial 59, [17, 75, 39, 76, 65], ⟨589, true, (53939/500000)⟩⟩]
def state60 : List Endpoint := [⟨589, true, (53939/500000)⟩, ⟨248, true, (3877/31250)⟩, ⟨457, true, (93071/1000000)⟩, ⟨235, true, (206503/1000000)⟩, ⟨234, true, (12851/100000)⟩, ⟨236, true, (141073/1000000)⟩, ⟨68, true, (138697/1000000)⟩, ⟨36, true, (14261/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 60, [33, 0, 18, 73, 55], ⟨59, true, (11959/125000)⟩⟩, ⟨.polynomial 12, [9, 50, 19, 88, 62], ⟨38, true, (60363/500000)⟩⟩, ⟨.polynomial 19, [37, 82, 88, 96, 94, 5, 61], ⟨27, true, (34889/200000)⟩⟩, ⟨.polynomial 23, [7, 25, 20, 83, 14, 5, 61], ⟨257, true, (33803/250000)⟩⟩, ⟨.polynomial 24, [53, 94, 22, 83, 2, 40, 72], ⟨168, true, (12451/100000)⟩⟩, ⟨.polynomial 61, [23, 57, 5, 95, 4, 0, 70], ⟨156, true, (61569/500000)⟩⟩, ⟨.polynomial 26, [10, 77, 23, 57, 17, 80, 64], ⟨278, true, (147759/1000000)⟩⟩, ⟨.polynomial 34, [12, 92, 86], ⟨123, true, (327073/1000000)⟩⟩]
def state61 : List Endpoint := [⟨123, true, (327073/1000000)⟩, ⟨278, true, (147759/1000000)⟩, ⟨156, true, (61569/500000)⟩, ⟨168, true, (12451/100000)⟩, ⟨257, true, (33803/250000)⟩, ⟨27, true, (34889/200000)⟩, ⟨38, true, (60363/500000)⟩, ⟨59, true, (11959/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨123, true, (327073/1000000)⟩, ⟨278, true, (147759/1000000)⟩, ⟨156, true, (61569/500000)⟩, ⟨257, true, (33803/250000)⟩, ⟨27, true, (34889/200000)⟩, ⟨38, true, (60363/500000)⟩, ⟨248, true, (3877/31250)⟩, ⟨457, true, (93071/1000000)⟩, ⟨234, true, (12851/100000)⟩, ⟨236, true, (141073/1000000)⟩, ⟨68, true, (138697/1000000)⟩, ⟨36, true, (14261/125000)⟩, ⟨246, true, (339881/1000000)⟩, ⟨57, true, (41451/125000)⟩, ⟨45, true, (369283/1000000)⟩, ⟨124, true, (709643/1000000)⟩, ⟨58, true, (8809/12500)⟩, ⟨367, true, (32951/250000)⟩, ⟨146, true, (40889/250000)⟩, ⟨579, true, (24867/250000)⟩, ⟨147, true, (142761/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨568, false, (25101/40000)⟩, ⟨346, false, (340077/500000)⟩, ⟨134, false, (436249/500000)⟩, ⟨345, false, (139407019757/250000000000)⟩, ⟨128, false, (829186455327/1000000000000)⟩, ⟨258, false, (419029229191/500000000000)⟩, ⟨124, false, (436249/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (163942810449/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (655772638969/1000000000000)⟩, ⟨35, false, (875801/1000000)⟩, ⟨29, false, (4750467069/8800000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (63751/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (110592980243/250000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 4, 5, 6, 9, 10, 12, 13, 14, 15, 17, 20, 22, 25, 26, 29, 47, 54, 56, 57, 58, 59, 61, 62, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 66, [50, 3, 7], ⟨245, true, (321283/1000000)⟩⟩, ⟨.polynomial 71, [48, 46, 8], ⟨345, true, (279071/1000000)⟩⟩, ⟨.polynomial 64, [14, 33], ⟨256, true, (22127/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [40, 53, 59, 7, 17, 2], ⟨457, true, (23269/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [40, 52, 56, 62, 17, 7, 23], ⟨567, true, (72809/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [39, 49, 59, 16, 19, 3, 48], ⟨456, true, (36657/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [38, 50, 55, 15, 7, 29, 44], ⟨678, true, (52437/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [37, 25, 56, 19, 15, 7], ⟨236, true, (141109/1000000)⟩⟩]
def state62 : List Endpoint := [⟨236, true, (141109/1000000)⟩, ⟨678, true, (52437/500000)⟩, ⟨456, true, (36657/200000)⟩, ⟨567, true, (72809/500000)⟩, ⟨457, true, (23269/250000)⟩, ⟨256, true, (22127/200000)⟩, ⟨345, true, (279071/1000000)⟩, ⟨245, true, (321283/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [35, 4, 53, 55, 0, 20, 5], ⟨267, true, (76977/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [34, 51, 26, 56, 55, 52, 11], ⟨157, true, (167633/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [34, 3, 49, 5, 26, 20], ⟨78, true, (13833/100000)⟩⟩, ⟨.polynomial 45, [64, 4], ⟨58, true, (176181/250000)⟩⟩, ⟨.polynomial 65, [70, 67, 9], ⟨25, true, (59327/200000)⟩⟩, ⟨.polynomial 0, [70, 68, 7], ⟨45, true, (73857/200000)⟩⟩, ⟨.polynomial 49, [70, 3, 55], ⟨48, true, (32433/100000)⟩⟩, ⟨.polynomial 50, [70, 68, 10], ⟨57, true, (165809/500000)⟩⟩]
def state63 : List Endpoint := [⟨57, true, (165809/500000)⟩, ⟨48, true, (32433/100000)⟩, ⟨45, true, (73857/200000)⟩, ⟨25, true, (59327/200000)⟩, ⟨58, true, (176181/250000)⟩, ⟨78, true, (13833/100000)⟩, ⟨157, true, (167633/1000000)⟩, ⟨267, true, (76977/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 52, [8, 65, 60], ⟨123, true, (327109/1000000)⟩⟩, ⟨.polynomial 68, [67, 20, 13], ⟨245, true, (40161/125000)⟩⟩, ⟨.polynomial 53, [68, 9, 60], ⟨246, true, (169977/500000)⟩⟩, ⟨.polynomial 2, [78, 7, 6, 24, 54], ⟨28, true, (115723/1000000)⟩⟩, ⟨.polynomial 4, [77, 8, 5, 75, 53], ⟨68, true, (69349/500000)⟩⟩, ⟨.polynomial 63, [29, 70, 4, 2, 51], ⟨236, true, (2823/20000)⟩⟩, ⟨.polynomial 5, [5, 28, 73, 37, 50], ⟨234, true, (64267/500000)⟩⟩, ⟨.polynomial 70, [9, 73, 79, 5, 60], ⟨457, true, (93077/1000000)⟩⟩]
def state64 : List Endpoint := [⟨457, true, (93077/1000000)⟩, ⟨234, true, (64267/500000)⟩, ⟨236, true, (2823/20000)⟩, ⟨68, true, (69349/500000)⟩, ⟨28, true, (115723/1000000)⟩, ⟨246, true, (169977/500000)⟩, ⟨245, true, (40161/125000)⟩, ⟨123, true, (327109/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨457, true, (93077/1000000)⟩, ⟨234, true, (64267/500000)⟩, ⟨236, true, (2823/20000)⟩, ⟨68, true, (69349/500000)⟩, ⟨28, true, (115723/1000000)⟩, ⟨123, true, (327109/1000000)⟩, ⟨57, true, (165809/500000)⟩, ⟨48, true, (32433/100000)⟩, ⟨58, true, (176181/250000)⟩, ⟨157, true, (167633/1000000)⟩, ⟨156, true, (61569/500000)⟩, ⟨124, true, (709643/1000000)⟩, ⟨579, true, (24867/250000)⟩, ⟨147, true, (142761/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨568, false, (25101/40000)⟩, ⟨134, false, (436249/500000)⟩, ⟨258, false, (419029229191/500000000000)⟩, ⟨123, false, (163942810449/250000000000)⟩, ⟨35, false, (875801/1000000)⟩, ⟨29, false, (4750467069/8800000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 7, 8, 9, 12, 14, 26, 39, 43, 44, 45, 46, 47, 48, 50, 53, 56, 59, 60, 62, 63, 64, 65, 68, 69, 72, 73, 75, 76, 78, 82, 83] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 12, [4, 14, 8, 31, 19], ⟨38, true, (12073/100000)⟩⟩, ⟨.polynomial 23, [2, 10, 12, 29, 6, 1, 19], ⟨257, true, (2113/15625)⟩⟩, ⟨.polynomial 24, [16, 35, 10, 29, 1, 12, 23], ⟨168, true, (124511/1000000)⟩⟩, ⟨.polynomial 26, [4, 26, 14, 19, 8, 29, 21], ⟨278, true, (73887/500000)⟩⟩, ⟨.polynomial 72, [37, 7, 1], ⟨18, true, (356209/1000000)⟩⟩, ⟨.polynomial 34, [7, 35, 32], ⟨123, true, (6543/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [28, 35, 38, 40, 12, 4, 18], ⟨567, true, (145623/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [27, 34, 37, 9, 3, 23, 30], ⟨678, true, (26219/250000)⟩⟩]
def state65 : List Endpoint := [⟨678, true, (26219/250000)⟩, ⟨567, true, (145623/1000000)⟩, ⟨123, true, (6543/20000)⟩, ⟨18, true, (356209/1000000)⟩, ⟨278, true, (73887/500000)⟩, ⟨168, true, (124511/1000000)⟩, ⟨257, true, (2113/15625)⟩, ⟨38, true, (12073/100000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [25, 0, 32, 1, 16, 11], ⟨78, true, (138333/1000000)⟩⟩]
def state66 : List Endpoint := [⟨78, true, (138333/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-32433/100000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-176181/250000),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-356209/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-6543/20000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-709643/1000000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-153987/500000),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-153987/500000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-69349/500000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-142761/1000000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-138333/1000000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor21 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (32433/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((32433/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (176181/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((176181/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (356209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((356209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (6543/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((6543/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (709643/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((709643/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (69349/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((69349/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (142761/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((142761/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (138333/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((138333/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((99/800),(257993/500000)), ((124257/1000000),(100131/200000)), ((106487/200000),(875743/1000000)), ((42963/100000),(34887/40000)), ((42963/100000),(875743/1000000)), ((68333/125000),(34887/40000)), ((124257/1000000),(14243/31250)), ((16403/62500),(642229/1000000)), ((275179/500000),(220/251)), ((127387/500000),(91179/125000)), ((157313/200000),1), ((99/800),(523099/1000000)), ((37047/250000),(31657/55000)), ((72957/100000),1)]

def box0 : Box := [((123729/1000000),(516289/1000000)), ((124199/1000000),(125211/250000)), ((532227/1000000),(875801/1000000)), ((13421/31250),(436249/500000)), ((429241/1000000),(875801/1000000)), ((546237/1000000),(872261/1000000)), ((124199/1000000),(228079/500000)), ((65603/250000),(642579/1000000)), ((274917/500000),(220/251)), ((127233/500000),(182473/250000)), ((7863/10000),1), ((123729/1000000),(523381/1000000)), ((29551/200000),(31657/55000)), ((363703/500000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(13421/31250)⟩, ⟨1,11,false,(523381/1000000)⟩, ⟨2,0,false,(516289/1000000)⟩, ⟨3,1,false,(125211/250000)⟩, ⟨4,5,true,(546237/1000000)⟩, ⟨5,12,true,(29551/200000)⟩, ⟨6,10,true,(7863/10000)⟩, ⟨7,5,false,(872261/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123729/1000000),(516289/1000000)), ((124199/1000000),(125211/250000)), ((532227/1000000),(875801/1000000)), ((13421/31250),(436249/500000)), ((429241/1000000),(875801/1000000)), ((546237/1000000),(872261/1000000)), ((124243/1000000),(455851/1000000)), ((262427/1000000),(160583/250000)), ((550077/1000000),(220/251)), ((63657/250000),(182427/250000)), ((7863/10000),1), ((123729/1000000),(523381/1000000)), ((29551/200000),(31657/55000)), ((728979/1000000),1)]
def cutGroup1 : List Cut := [⟨7,13,true,(728979/1000000)⟩, ⟨8,6,true,(124243/1000000)⟩, ⟨9,7,false,(160583/250000)⟩, ⟨10,7,true,(262427/1000000)⟩, ⟨11,9,false,(182427/250000)⟩, ⟨12,9,true,(63657/250000)⟩, ⟨13,6,false,(455851/1000000)⟩, ⟨14,8,true,(550077/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((99/800),(516289/1000000)), ((124243/1000000),(125211/250000)), ((532377/1000000),(875757/1000000)), ((85903/200000),(872261/1000000)), ((13421/31250),(875757/1000000)), ((546237/1000000),(872261/1000000)), ((124243/1000000),(455851/1000000)), ((262427/1000000),(160583/250000)), ((550077/1000000),(220/251)), ((63657/250000),(182427/250000)), ((7863/10000),1), ((123729/1000000),(523381/1000000)), ((29551/200000),(31657/55000)), ((728979/1000000),1)]
def cutGroup2 : List Cut := [⟨15,3,false,(872261/1000000)⟩, ⟨16,2,false,(875757/1000000)⟩, ⟨17,4,false,(875757/1000000)⟩, ⟨18,1,true,(124243/1000000)⟩, ⟨19,4,true,(13421/31250)⟩, ⟨20,2,true,(532377/1000000)⟩, ⟨21,0,true,(99/800)⟩, ⟨0,3,true,(85903/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((99/800),(129013/250000)), ((124243/1000000),(250349/500000)), ((532377/1000000),(875757/1000000)), ((85903/200000),(872261/1000000)), ((13421/31250),(875757/1000000)), ((54657/100000),(174439/200000)), ((124243/1000000),(455851/1000000)), ((262427/1000000),(160583/250000)), ((550077/1000000),(220/251)), ((63657/250000),(182427/250000)), ((786517/1000000),1), ((99/800),(523139/1000000)), ((148091/1000000),(31657/55000)), ((728979/1000000),1)]
def cutGroup3 : List Cut := [⟨1,11,false,(523139/1000000)⟩, ⟨2,0,false,(129013/250000)⟩, ⟨22,11,true,(99/800)⟩, ⟨3,1,false,(250349/500000)⟩, ⟨4,5,true,(54657/100000)⟩, ⟨5,12,true,(148091/1000000)⟩, ⟨6,10,true,(786517/1000000)⟩, ⟨7,5,false,(174439/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((99/800),(129013/250000)), ((124243/1000000),(250349/500000)), ((532377/1000000),(875757/1000000)), ((85903/200000),(872261/1000000)), ((13421/31250),(875757/1000000)), ((54657/100000),(174439/200000)), ((124257/1000000),(455793/1000000)), ((16403/62500),(2569/4000)), ((137577/250000),(220/251)), ((254751/1000000),(182373/250000)), ((786517/1000000),1), ((99/800),(523139/1000000)), ((148091/1000000),(31657/55000)), ((729439/1000000),1)]
def cutGroup4 : List Cut := [⟨7,13,true,(729439/1000000)⟩, ⟨8,6,true,(124257/1000000)⟩, ⟨9,7,false,(2569/4000)⟩, ⟨10,7,true,(16403/62500)⟩, ⟨11,9,false,(182373/250000)⟩, ⟨12,9,true,(254751/1000000)⟩, ⟨13,6,false,(455793/1000000)⟩, ⟨14,8,true,(137577/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((99/800),(129013/250000)), ((124257/1000000),(250349/500000)), ((532423/1000000),(875743/1000000)), ((42963/100000),(174439/200000)), ((85903/200000),(875743/1000000)), ((54657/100000),(174439/200000)), ((124257/1000000),(455793/1000000)), ((16403/62500),(2569/4000)), ((137577/250000),(220/251)), ((254751/1000000),(182373/250000)), ((786517/1000000),1), ((99/800),(523099/1000000)), ((148091/1000000),(31657/55000)), ((729439/1000000),1)]
def cutGroup5 : List Cut := [⟨15,3,false,(174439/200000)⟩, ⟨16,2,false,(875743/1000000)⟩, ⟨17,4,false,(875743/1000000)⟩, ⟨18,1,true,(124257/1000000)⟩, ⟨19,4,true,(85903/200000)⟩, ⟨20,2,true,(532423/1000000)⟩, ⟨0,3,true,(42963/100000)⟩, ⟨1,11,false,(523099/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((99/800),(257993/500000)), ((124257/1000000),(100131/200000)), ((532423/1000000),(875743/1000000)), ((42963/100000),(174439/200000)), ((85903/200000),(875743/1000000)), ((68333/125000),(34887/40000)), ((124257/1000000),(455793/1000000)), ((16403/62500),(642229/1000000)), ((137577/250000),(220/251)), ((254751/1000000),(182373/250000)), ((157313/200000),1), ((99/800),(523099/1000000)), ((37047/250000),(31657/55000)), ((72957/100000),1)]
def cutGroup6 : List Cut := [⟨2,0,false,(257993/500000)⟩, ⟨3,1,false,(100131/200000)⟩, ⟨4,5,true,(68333/125000)⟩, ⟨5,12,true,(37047/250000)⟩, ⟨6,10,true,(157313/200000)⟩, ⟨7,5,false,(34887/40000)⟩, ⟨7,13,true,(72957/100000)⟩, ⟨9,7,false,(642229/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨11,9,false,(91179/125000)⟩, ⟨12,9,true,(127387/500000)⟩, ⟨13,6,false,(14243/31250)⟩, ⟨14,8,true,(275179/500000)⟩, ⟨15,3,false,(34887/40000)⟩, ⟨19,4,true,(42963/100000)⟩, ⟨20,2,true,(106487/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR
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
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  exact coordinate_bounds p hbox hs hstate66


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpppmmmp.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR
  exact Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpppmmmpm
