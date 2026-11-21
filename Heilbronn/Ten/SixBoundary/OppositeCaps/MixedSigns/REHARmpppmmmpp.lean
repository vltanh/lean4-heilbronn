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

/-! The scalar contradiction of the HA/RE route Rmpppmmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmmpp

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

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (7,9,3) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) true] ++ base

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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (7,9,8) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩]) ht10 (by rfl)
  let tb19 := (Bracket.fact (7,9,4) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht18 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    have hp : InTriangle (W 6) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,7) false
    exact h
  let tb20 := (Bracket.fact (0,4,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (14437485709/27500000000)⟩, ⟨145, false, (2242305659/4000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (13183458011/25000000000)⟩, ⟨134, false, (174583/200000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨289, false, (54587882223/62500000000)⟩, ⟨129, false, (1245947086259/2200000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨125, false, (82847000747/100000000000)⟩, ⟨249, false, (216849619539/250000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨234, false, (524971081/800000000)⟩, ⟨89, false, (109537/125000)⟩, ⟨19, false, (23717772627/55000000000)⟩, ⟨18, false, (749211/1000000)⟩, ⟨58, false, (109537/125000)⟩, ⟨14, false, (749211/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (5249721477/8000000000)⟩, ⟨29, false, (2974500853189/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (279/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (117554155691/500000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (19517933751/200000000000)⟩, ⟨145, true, (25417/200000)⟩, ⟨378, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2191732977/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (1757694341/4000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (35925589107/125000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (5949752767/12500000000)⟩, ⟨34, true, (70957701353/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (14437485709/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((14437485709/27500000000))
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
    cap_seed hs (2,8,9) true (54587882223/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((54587882223/62500000000))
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
    cap_seed hs (2,5,1) true (82847000747/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((82847000747/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (216849619539/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((216849619539/250000000000))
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
    cap_seed hs (2,3,4) true (524971081/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((524971081/800000000))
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
    cap_seed hs (0,1,9) false (23717772627/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((23717772627/55000000000))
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
    cap_seed hs (0,2,9) true (2974500853189/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((2974500853189/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (117554155691/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmmmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-117554155691/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,1,8⟩
def clause : Clause := [[(-1,[23, 18]), (-1,[12, 38]), (1,[28, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(1,[124, 268]), (-1,[246, 128]), (-1,[248, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,6,8⟩
def clause : Clause := [[(-1,[12, 168]), (1,[16, 128]), (-1,[18, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,6,8⟩
def clause : Clause := [[(-1,[124, 168]), (-1,[126, 148]), (1,[128, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,5,6,8⟩
def clause : Clause := [[(-1,[125, 168]), (-1,[126, 158]), (1,[128, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,1,7,8⟩
def clause : Clause := [[(-1,[16, 678]), (-1,[67, 168]), (1,[68, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,2,1,8,9⟩
def clause : Clause := [[(-1,[126, 689]), (1,[268, 169]), (-1,[269, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,0,1,6,8⟩
def clause : Clause := [[(-1,[17, 678]), (-1,[67, 178]), (1,[78, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,2,3,1⟩
def clause : Clause := [[(-1,[28, 138]), (1,[38, 128]), (-1,[18, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,0,5,1,7⟩
def clause : Clause := [[(-1,[58, 178]), (1,[18, 578]), (-1,[78, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨8,0,1,6,7⟩
def clause : Clause := [[(-1,[18, 678]), (-1,[68, 178]), (1,[78, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(1,[18, 789]), (-1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(-1,[357, 89]), (-1,[579, 38]), (1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(-1,[58, 269]), (-1,[589, 26]), (1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (-1,[47, 235]), (1,[27, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(1,[17, 358]), (-1,[178, 35]), (-1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 5 1 6 7 8
def clause : Clause := [[(1,[167, 358]), (-1,[678, 135]), (-1,[178, 356]), (-1,[168, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 7 2 1 6 8
def clause : Clause := [[(-1,[126, 478]), (-1,[168, 247]), (1,[268, 147]), (-1,[128, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 4 9 0 1 7 8
def clause : Clause := [[(-1,[17, 489]), (-1,[178, 49]), (-1,[78, 149]), (1,[18, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 7 2 3 1 8
def clause : Clause := [[(-1,[123, 578]), (1,[138, 257]), (-1,[128, 357]), (-1,[238, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 1 6 0 5 8 9
def clause : Clause := [[(-1,[58, 169]), (-1,[589, 16]), (1,[89, 156]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 6 7 0 2 1 8
def clause : Clause := [[(-1,[12, 678]), (-1,[128, 67]), (1,[18, 267]), (-1,[28, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 6 9 2 3 1 8
def clause : Clause := [[(-1,[123, 689]), (-1,[138, 269]), (1,[128, 369]), (-1,[238, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 7 8 2 4 1 6
def clause : Clause := [[(-1,[124, 678]), (1,[146, 278]), (-1,[126, 478]), (-1,[246, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 7 9 2 3 1 8
def clause : Clause := [[(-1,[123, 789]), (1,[138, 279]), (-1,[128, 379]), (-1,[238, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,1,8,9)
def clause : Clause := [[(-1,[18]), (1,[89]), (1,[19]), (-1,[189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (-1,[178]), (1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (2,3,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨0,1,6,7,8⟩
def clause : Clause := [[(-1,[16, 78]), (1,[17, 68]), (-1,[18, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨2,0,3,1,8⟩
def clause : Clause := [[(-1,[23, 128]), (-1,[12, 238]), (1,[28, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨3,2,5,1,7⟩
def clause : Clause := [[(1,[235, 137]), (-1,[123, 357]), (-1,[237, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,0,2,1,8⟩
def clause : Clause := [[(-1,[26, 168]), (1,[16, 268]), (-1,[68, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,2,4,1,8⟩
def clause : Clause := [[(-1,[246, 168]), (-1,[126, 468]), (1,[268, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,2,5,1,8⟩
def clause : Clause := [[(-1,[256, 168]), (-1,[126, 568]), (1,[268, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (1,[17, 578]), (-1,[78, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (-1,[67, 578]), (1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(-1,[237, 157]), (1,[257, 137]), (-1,[127, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,2,4,5,6⟩
def clause : Clause := [[(-1,[247, 567]), (-1,[257, 467]), (1,[267, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (-1,[127, 467]), (1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,2,4,6,8⟩
def clause : Clause := [[(-1,[247, 678]), (1,[267, 478]), (-1,[278, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨8,2,1,6,7⟩
def clause : Clause := [[(-1,[128, 678]), (-1,[268, 178]), (1,[278, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 7 2 1 6 8
def clause : Clause := [[(-1,[126, 78]), (-1,[168, 27]), (1,[268, 17]), (-1,[128, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 8 2 5 1 9
def clause : Clause := [[(1,[125, 89]), (-1,[159, 28]), (-1,[129, 58]), (-1,[259, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 3 0 1 6 8
def clause : Clause := [[(-1,[16, 238]), (-1,[168, 23]), (-1,[68, 123]), (1,[18, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 1 0 6 7 8
def clause : Clause := [[(-1,[67, 128]), (-1,[678, 12]), (-1,[78, 126]), (1,[68, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 6 4 1 8 9
def clause : Clause := [[(-1,[148, 269]), (1,[189, 246]), (-1,[489, 126]), (-1,[149, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 2 8 3 5 1 6
def clause : Clause := [[(-1,[135, 268]), (-1,[156, 238]), (-1,[136, 258]), (1,[356, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 2 8 3 5 1 7
def clause : Clause := [[(-1,[135, 278]), (-1,[157, 238]), (1,[137, 258]), (-1,[357, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 4 7 2 3 1 8
def clause : Clause := [[(-1,[123, 478]), (-1,[138, 247]), (1,[128, 347]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 5 1 2 4 6 7
def clause : Clause := [[(1,[246, 157]), (-1,[467, 125]), (-1,[267, 145]), (-1,[247, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 1 7 0 4 5 6
def clause : Clause := [[(-1,[45, 167]), (1,[456, 17]), (-1,[56, 147]), (-1,[46, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [[(-1,[245, 167]), (-1,[145, 267]), (-1,[125, 467]), (1,[124, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 7 8 2 4 5 1
def clause : Clause := [[(-1,[245, 178]), (-1,[145, 278]), (-1,[125, 478]), (1,[124, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨6,0,2,5,7⟩
def clause : Clause := [[(1,[26, 567]), (-1,[56, 267]), (-1,[67, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨6,0,2,1,7⟩
def clause : Clause := [[(-1,[26, 167]), (1,[16, 267]), (-1,[67, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨6,0,2,1,9⟩
def clause : Clause := [[(1,[26, 169]), (-1,[16, 269]), (-1,[69, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(-1,[26, 678]), (-1,[67, 268]), (1,[68, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨6,0,2,7,9⟩
def clause : Clause := [[(1,[26, 679]), (-1,[67, 269]), (-1,[69, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨6,0,5,1,9⟩
def clause : Clause := [[(-1,[56, 169]), (-1,[16, 569]), (1,[69, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨6,0,5,7,9⟩
def clause : Clause := [[(-1,[56, 679]), (-1,[67, 569]), (1,[69, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨6,0,1,7,9⟩
def clause : Clause := [[(1,[16, 679]), (-1,[67, 169]), (-1,[69, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,4,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C70.terms (by
      have h := p.upper_area.1
      norm_num [C70.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C71.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 1) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C71.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 37], ⟨167, false, (54613/200000)⟩⟩, ⟨.polynomial 1, [81, 77, 41], ⟨45, true, (283589/1000000)⟩⟩, ⟨.polynomial 2, [21, 74, 69], ⟨168, false, (563211/1000000)⟩⟩, ⟨.polynomial 3, [16, 63, 58], ⟨146, false, (100183/200000)⟩⟩, ⟨.polynomial 4, [13, 59, 34], ⟨268, false, (461197/1000000)⟩⟩, ⟨.polynomial 5, [92, 75, 90, 86, 28], ⟨28, true, (22307/200000)⟩⟩, ⟨.polynomial 6, [70, 64, 69, 67, 15], ⟨234, true, (27151/250000)⟩⟩, ⟨.polynomial 7, [67, 61, 65, 62, 20], ⟨268, true, (231723/1000000)⟩⟩]
def state0 : List Endpoint := [⟨268, true, (231723/1000000)⟩, ⟨234, true, (27151/250000)⟩, ⟨28, true, (22307/200000)⟩, ⟨268, false, (461197/1000000)⟩, ⟨146, false, (100183/200000)⟩, ⟨168, false, (563211/1000000)⟩, ⟨45, true, (283589/1000000)⟩, ⟨167, false, (54613/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 53, 71, 55, 11], ⟨235, true, (85947/500000)⟩⟩, ⟨.polynomial 9, [70, 48, 67, 50, 23], ⟨148, true, (110667/1000000)⟩⟩, ⟨.polynomial 10, [84, 48, 83, 49, 32], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 11, [62, 44, 58, 49, 13], ⟨359, true, (3719/31250)⟩⟩, ⟨.polynomial 12, [59, 44, 58, 46, 16], ⟨157, true, (7423/62500)⟩⟩, ⟨.polynomial 13, [98, 43, 83, 68, 22], ⟨16, true, (27151/250000)⟩⟩, ⟨.polynomial 14, [75, 47, 67, 55, 25], ⟨149, true, (60351/500000)⟩⟩, ⟨.polynomial 15, [76, 45, 70, 5, 24], ⟨146, true, (244741/1000000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (244741/1000000)⟩, ⟨149, true, (60351/500000)⟩, ⟨16, true, (27151/250000)⟩, ⟨157, true, (7423/62500)⟩, ⟨359, true, (3719/31250)⟩, ⟨589, true, (106073/1000000)⟩, ⟨148, true, (110667/1000000)⟩, ⟨235, true, (85947/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [72, 46, 71, 50, 25], ⟨156, true, (122481/1000000)⟩⟩, ⟨.polynomial 17, [71, 50, 70, 51, 28], ⟨189, true, (157081/1000000)⟩⟩, ⟨.polynomial 18, [4, 45, 86, 48, 17], ⟨68, true, (132009/1000000)⟩⟩, ⟨.polynomial 19, [74, 45, 71, 49, 14], ⟨169, true, (2813/25000)⟩⟩, ⟨.polynomial 20, [91, 47, 88, 49, 19], ⟨78, true, (25339/200000)⟩⟩, ⟨.polynomial 21, [15, 64, 91, 84, 30], ⟨38, true, (114811/1000000)⟩⟩, ⟨.polynomial 22, [100, 56, 92, 61, 42], ⟨148, true, (37127/250000)⟩⟩, ⟨.polynomial 23, [101, 12, 88, 62, 43], ⟨489, true, (4297/40000)⟩⟩]
def state2 : List Endpoint := [⟨489, true, (4297/40000)⟩, ⟨148, true, (37127/250000)⟩, ⟨38, true, (114811/1000000)⟩, ⟨78, true, (25339/200000)⟩, ⟨169, true, (2813/25000)⟩, ⟨68, true, (132009/1000000)⟩, ⟨189, true, (157081/1000000)⟩, ⟨156, true, (122481/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [98, 53, 3, 58, 43], ⟨578, true, (7869/62500)⟩⟩, ⟨.polynomial 25, [95, 52, 6, 54, 22], ⟨78, true, (68197/500000)⟩⟩, ⟨.polynomial 26, [7, 8, 91, 56, 45], ⟨689, true, (286117/1000000)⟩⟩, ⟨.polynomial 27, [1, 9, 92, 56, 46], ⟨789, true, (114743/1000000)⟩⟩, ⟨.polynomial 28, [97, 17, 93, 61, 28], ⟨59, true, (21567/200000)⟩⟩, ⟨.polynomial 29, [86, 62, 82, 67, 30], ⟨259, true, (19769/200000)⟩⟩, ⟨.polynomial 30, [94, 110, 74, 116, 85, 113, 51], ⟨236, true, (6531/62500)⟩⟩, ⟨.polynomial 31, [77, 96, 62, 9, 19, 5, 51], ⟨379, true, (104361/1000000)⟩⟩]
def state3 : List Endpoint := [⟨379, true, (104361/1000000)⟩, ⟨236, true, (6531/62500)⟩, ⟨259, true, (19769/200000)⟩, ⟨59, true, (21567/200000)⟩, ⟨789, true, (114743/1000000)⟩, ⟨689, true, (286117/1000000)⟩, ⟨78, true, (68197/500000)⟩, ⟨578, true, (7869/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [79, 92, 15, 25, 76, 94, 45], ⟨356, true, (92533/500000)⟩⟩, ⟨.polynomial 33, [80, 92, 20, 26, 79, 94, 47], ⟨137, true, (85657/500000)⟩⟩, ⟨.polynomial 34, [108, 86, 23, 118, 5, 26, 51], ⟨256, true, (4537/40000)⟩⟩, ⟨.polynomial 35, [121, 81, 94, 117, 114, 26, 41], ⟨27, true, (76737/500000)⟩⟩, ⟨.polynomial 36, [65, 118, 10, 83, 106, 82, 40], ⟨17, true, (319711/1000000)⟩⟩, ⟨.polynomial 37, [64, 84, 66, 4, 67, 83, 41], ⟨167, true, (159147/1000000)⟩⟩, ⟨.polynomial 38, [36, 82, 114, 88, 118, 85, 61], ⟨456, true, (164589/1000000)⟩⟩, ⟨.polynomial 39, [115, 5, 107, 86, 114, 83, 62], ⟨567, true, (62971/500000)⟩⟩]
def state4 : List Endpoint := [⟨567, true, (62971/500000)⟩, ⟨456, true, (164589/1000000)⟩, ⟨167, true, (159147/1000000)⟩, ⟨17, true, (319711/1000000)⟩, ⟨27, true, (76737/500000)⟩, ⟨256, true, (4537/40000)⟩, ⟨137, true, (85657/500000)⟩, ⟨356, true, (92533/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨567, true, (62971/500000)⟩, ⟨456, true, (164589/1000000)⟩, ⟨167, true, (159147/1000000)⟩, ⟨17, true, (319711/1000000)⟩, ⟨27, true, (76737/500000)⟩, ⟨256, true, (4537/40000)⟩, ⟨137, true, (85657/500000)⟩, ⟨379, true, (104361/1000000)⟩, ⟨236, true, (6531/62500)⟩, ⟨259, true, (19769/200000)⟩, ⟨59, true, (21567/200000)⟩, ⟨789, true, (114743/1000000)⟩, ⟨689, true, (286117/1000000)⟩, ⟨78, true, (68197/500000)⟩, ⟨578, true, (7869/62500)⟩, ⟨489, true, (4297/40000)⟩, ⟨148, true, (37127/250000)⟩, ⟨169, true, (2813/25000)⟩, ⟨189, true, (157081/1000000)⟩, ⟨146, true, (244741/1000000)⟩, ⟨149, true, (60351/500000)⟩, ⟨16, true, (27151/250000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨28, true, (22307/200000)⟩, ⟨268, false, (461197/1000000)⟩, ⟨146, false, (100183/200000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (13183458011/25000000000)⟩, ⟨134, false, (174583/200000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨289, false, (54587882223/62500000000)⟩, ⟨129, false, (1245947086259/2200000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨125, false, (82847000747/100000000000)⟩, ⟨249, false, (216849619539/250000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨234, false, (524971081/800000000)⟩, ⟨89, false, (109537/125000)⟩, ⟨19, false, (23717772627/55000000000)⟩, ⟨18, false, (749211/1000000)⟩, ⟨58, false, (109537/125000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (2974500853189/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (117554155691/500000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25417/200000)⟩, ⟨378, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2191732977/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5949752767/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 24, 25, 26, 29, 34, 35, 36, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 92, 94, 95, 99, 100, 101, 103, 104, 105, 106, 108, 109, 110, 114, 115, 116, 117, 119, 120, 122, 124, 125, 127] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [69, 54, 50, 70, 68, 56, 24], ⟨147, true, (107479/500000)⟩⟩, ⟨.polynomial 41, [4, 16, 50, 84, 14, 21, 43], ⟨479, true, (102447/1000000)⟩⟩, ⟨.polynomial 42, [81, 53, 20, 83, 80, 16, 42], ⟨157, true, (137027/1000000)⟩⟩, ⟨.polynomial 43, [77, 17, 71, 66, 76, 0, 29], ⟨257, true, (40729/250000)⟩⟩, ⟨.polynomial 44, [84, 21, 26, 25, 14, 54, 44], ⟨156, true, (136591/1000000)⟩⟩, ⟨.polynomial 45, [93, 52, 73, 82, 28, 7, 47], ⟨267, true, (60691/500000)⟩⟩, ⟨.polynomial 46, [80, 18, 67, 73, 79, 23, 38], ⟨369, true, (34877/250000)⟩⟩, ⟨.polynomial 47, [79, 54, 76, 61, 78, 56, 32], ⟨278, true, (197913/1000000)⟩⟩]
def state5 : List Endpoint := [⟨278, true, (197913/1000000)⟩, ⟨369, true, (34877/250000)⟩, ⟨267, true, (60691/500000)⟩, ⟨156, true, (136591/1000000)⟩, ⟨257, true, (40729/250000)⟩, ⟨157, true, (137027/1000000)⟩, ⟨479, true, (102447/1000000)⟩, ⟨147, true, (107479/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [82, 19, 76, 15, 81, 56, 34], ⟨279, true, (20487/125000)⟩⟩, ⟨.polynomial 49, [13, 93, 79], ⟨24, true, (169737/500000)⟩⟩, ⟨.polynomial 50, [97, 92, 15], ⟨25, true, (11977/40000)⟩⟩, ⟨.polynomial 51, [96, 93, 12], ⟨45, true, (350589/1000000)⟩⟩, ⟨.polynomial 52, [94, 89, 12], ⟨57, true, (155971/500000)⟩⟩, ⟨.polynomial 53, [34, 90, 15], ⟨17, true, (360751/1000000)⟩⟩, ⟨.polynomial 54, [56, 27, 63], ⟨17, false, (519817/1000000)⟩⟩, ⟨.polynomial 55, [94, 56, 55], ⟨189, false, (613529/1000000)⟩⟩]
def state6 : List Endpoint := [⟨189, false, (613529/1000000)⟩, ⟨17, false, (519817/1000000)⟩, ⟨17, true, (360751/1000000)⟩, ⟨57, true, (155971/500000)⟩, ⟨45, true, (350589/1000000)⟩, ⟨25, true, (11977/40000)⟩, ⟨24, true, (169737/500000)⟩, ⟨279, true, (20487/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [24, 85, 78], ⟨123, true, (4539/15625)⟩⟩, ⟨.polynomial 57, [53, 86, 36], ⟨246, false, (267587/500000)⟩⟩, ⟨.polynomial 58, [88, 12, 74], ⟨246, true, (153691/500000)⟩⟩, ⟨.polynomial 59, [89, 10, 17], ⟨249, true, (359343/1000000)⟩⟩, ⟨.polynomial 60, [25, 89, 15], ⟨125, true, (42877/125000)⟩⟩, ⟨.polynomial 61, [17, 13, 35], ⟨258, true, (486733/1000000)⟩⟩, ⟨.polynomial 62, [91, 16, 24], ⟨127, true, (373529/1000000)⟩⟩, ⟨.polynomial 63, [92, 90, 40], ⟨129, true, (7463/25000)⟩⟩]
def state7 : List Endpoint := [⟨129, true, (7463/25000)⟩, ⟨127, true, (373529/1000000)⟩, ⟨258, true, (486733/1000000)⟩, ⟨125, true, (42877/125000)⟩, ⟨249, true, (359343/1000000)⟩, ⟨246, true, (153691/500000)⟩, ⟨246, false, (267587/500000)⟩, ⟨123, true, (4539/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [16, 15, 35], ⟨289, true, (59569/125000)⟩⟩, ⟨.polynomial 65, [91, 31, 24], ⟨134, true, (59909/125000)⟩⟩, ⟨.polynomial 66, [89, 86, 40], ⟨358, true, (9747/31250)⟩⟩, ⟨.polynomial 67, [29, 76, 74], ⟨168, true, (345147/1000000)⟩⟩, ⟨.polynomial 68, [11, 59], ⟨239, true, (5187/40000)⟩⟩, ⟨.polynomial 69, [84, 11], ⟨248, true, (133043/1000000)⟩⟩, ⟨.polynomial 70, [4], ⟨145, false, (65091/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [77, 101, 115, 35, 41, 40, 88], ⟨579, true, (95787/1000000)⟩⟩]
def state8 : List Endpoint := [⟨579, true, (95787/1000000)⟩, ⟨145, false, (65091/125000)⟩, ⟨248, true, (133043/1000000)⟩, ⟨239, true, (5187/40000)⟩, ⟨168, true, (345147/1000000)⟩, ⟨358, true, (9747/31250)⟩, ⟨134, true, (59909/125000)⟩, ⟨289, true, (59569/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [77, 99, 108, 119, 19, 28, 0], ⟨567, true, (289/2000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [18, 35, 110, 54, 112, 46], ⟨68, true, (152659/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [76, 6, 0, 55, 123, 17, 107], ⟨236, true, (133241/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [77, 7, 1, 56, 23, 94, 93], ⟨456, true, (218611/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [78, 8, 2, 57, 116, 89], ⟨568, true, (367617/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [79, 9, 3, 58, 47, 89, 59], ⟨569, true, (101729/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [80, 10, 4, 59, 113, 56], ⟨689, true, (351719/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [81, 88, 52, 25, 128, 22, 112], ⟨237, true, (64477/500000)⟩⟩]
def state9 : List Endpoint := [⟨237, true, (64477/500000)⟩, ⟨689, true, (351719/1000000)⟩, ⟨569, true, (101729/1000000)⟩, ⟨568, true, (367617/1000000)⟩, ⟨456, true, (218611/1000000)⟩, ⟨236, true, (133241/1000000)⟩, ⟨68, true, (152659/1000000)⟩, ⟨567, true, (289/2000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨237, true, (64477/500000)⟩, ⟨689, true, (351719/1000000)⟩, ⟨569, true, (101729/1000000)⟩, ⟨568, true, (367617/1000000)⟩, ⟨456, true, (218611/1000000)⟩, ⟨236, true, (133241/1000000)⟩, ⟨68, true, (152659/1000000)⟩, ⟨567, true, (289/2000)⟩, ⟨145, false, (65091/125000)⟩, ⟨248, true, (133043/1000000)⟩, ⟨239, true, (5187/40000)⟩, ⟨168, true, (345147/1000000)⟩, ⟨358, true, (9747/31250)⟩, ⟨289, true, (59569/125000)⟩, ⟨129, true, (7463/25000)⟩, ⟨127, true, (373529/1000000)⟩, ⟨258, true, (486733/1000000)⟩, ⟨125, true, (42877/125000)⟩, ⟨249, true, (359343/1000000)⟩, ⟨246, true, (153691/500000)⟩, ⟨123, true, (4539/15625)⟩, ⟨189, false, (613529/1000000)⟩, ⟨17, true, (360751/1000000)⟩, ⟨45, true, (350589/1000000)⟩, ⟨25, true, (11977/40000)⟩, ⟨24, true, (169737/500000)⟩, ⟨278, true, (197913/1000000)⟩, ⟨369, true, (34877/250000)⟩, ⟨257, true, (40729/250000)⟩, ⟨167, true, (159147/1000000)⟩, ⟨256, true, (4537/40000)⟩, ⟨137, true, (85657/500000)⟩, ⟨379, true, (104361/1000000)⟩, ⟨259, true, (19769/200000)⟩, ⟨59, true, (21567/200000)⟩, ⟨789, true, (114743/1000000)⟩, ⟨78, true, (68197/500000)⟩, ⟨489, true, (4297/40000)⟩, ⟨148, true, (37127/250000)⟩, ⟨189, true, (157081/1000000)⟩, ⟨146, true, (244741/1000000)⟩, ⟨149, true, (60351/500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (13183458011/25000000000)⟩, ⟨134, false, (174583/200000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨289, false, (54587882223/62500000000)⟩, ⟨129, false, (1245947086259/2200000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨125, false, (82847000747/100000000000)⟩, ⟨249, false, (216849619539/250000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨234, false, (524971081/800000000)⟩, ⟨89, false, (109537/125000)⟩, ⟨18, false, (749211/1000000)⟩, ⟨58, false, (109537/125000)⟩, ⟨45, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (117554155691/500000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25417/200000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2191732977/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5949752767/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 28, 29, 30, 32, 33, 36, 42, 45, 46, 47, 49, 50, 51, 53, 55, 56, 58, 59, 60, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 87, 89, 92, 93, 94, 95, 96, 97, 98, 99, 102, 103, 104, 105, 106, 107, 108, 109, 110, 113, 115, 117, 118, 119, 120, 122, 124, 125, 126, 127, 128, 129] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,1), 7, 4,5, false⟩, [57, 61, 36, 22, 23, 69, 68], ⟨457, true, (131179/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 5,8, true⟩, [58, 62, 37, 23, 85, 64], ⟨578, true, (32237/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [55, 1, 30, 80, 81, 75, 14], ⟨378, true, (15313/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [55, 43, 80, 22, 12, 79], ⟨268, true, (129277/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [56, 44, 81, 23, 56], ⟨146, false, (472533/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [57, 45, 82, 24, 53, 43], ⟨168, false, (435211/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 0,1, true⟩, [54, 17, 2, 83, 96, 89], ⟨16, true, (115987/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [55, 18, 3, 84, 59, 16], ⟨246, false, (49879/125000)⟩⟩]
def state10 : List Endpoint := [⟨246, false, (49879/125000)⟩, ⟨16, true, (115987/1000000)⟩, ⟨168, false, (435211/1000000)⟩, ⟨146, false, (472533/1000000)⟩, ⟨268, true, (129277/500000)⟩, ⟨378, true, (15313/125000)⟩, ⟨578, true, (32237/250000)⟩, ⟨457, true, (131179/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 2,5, true⟩, [56, 19, 4, 85, 58, 24], ⟨256, false, (338481/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,1, false⟩, [57, 20, 5, 86, 57], ⟨126, false, (28687/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [58, 21, 6, 87, 58], ⟨268, false, (7901/20000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 3,4, true⟩, [59, 22, 7, 88, 66, 55, 84], ⟨346, false, (135067/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,1, false⟩, [60, 23, 8, 89, 29, 75], ⟨156, true, (84167/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [61, 24, 9, 90, 27, 52], ⟨169, true, (141193/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [62, 75, 40, 29, 32, 55, 51], ⟨479, true, (138697/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [62, 1, 90, 92, 15, 46, 47], ⟨367, true, (60743/500000)⟩⟩]
def state11 : List Endpoint := [⟨367, true, (60743/500000)⟩, ⟨479, true, (138697/1000000)⟩, ⟨169, true, (141193/1000000)⟩, ⟨156, true, (84167/500000)⟩, ⟨346, false, (135067/200000)⟩, ⟨268, false, (7901/20000)⟩, ⟨126, false, (28687/125000)⟩, ⟨256, false, (338481/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [61, 15, 87, 90, 107, 41, 40], ⟨27, true, (20999/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [62, 16, 88, 91, 22, 36, 47], ⟨267, true, (150169/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [6, 84, 2, 92, 90, 87, 5], ⟨157, true, (175629/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,1, true⟩, [62, 17, 16, 90, 39, 36, 95], ⟨127, true, (373857/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,9, true⟩, [63, 18, 17, 91, 30, 53, 33], ⟨279, true, (34599/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [64, 19, 18, 92, 48, 23, 22], ⟨679, true, (77527/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [16, 82, 83, 51, 105, 28], ⟨78, true, (90461/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,3, false⟩, [17, 83, 84, 52, 43, 28, 102], ⟨237, true, (143801/1000000)⟩⟩]
def state12 : List Endpoint := [⟨237, true, (143801/1000000)⟩, ⟨78, true, (90461/500000)⟩, ⟨679, true, (77527/500000)⟩, ⟨279, true, (34599/200000)⟩, ⟨127, true, (373857/1000000)⟩, ⟨157, true, (175629/1000000)⟩, ⟨267, true, (150169/1000000)⟩, ⟨27, true, (20999/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨237, true, (143801/1000000)⟩, ⟨78, true, (90461/500000)⟩, ⟨679, true, (77527/500000)⟩, ⟨279, true, (34599/200000)⟩, ⟨127, true, (373857/1000000)⟩, ⟨157, true, (175629/1000000)⟩, ⟨267, true, (150169/1000000)⟩, ⟨27, true, (20999/125000)⟩, ⟨479, true, (138697/1000000)⟩, ⟨169, true, (141193/1000000)⟩, ⟨156, true, (84167/500000)⟩, ⟨268, false, (7901/20000)⟩, ⟨126, false, (28687/125000)⟩, ⟨256, false, (338481/1000000)⟩, ⟨246, false, (49879/125000)⟩, ⟨16, true, (115987/1000000)⟩, ⟨168, false, (435211/1000000)⟩, ⟨146, false, (472533/1000000)⟩, ⟨268, true, (129277/500000)⟩, ⟨378, true, (15313/125000)⟩, ⟨578, true, (32237/250000)⟩, ⟨457, true, (131179/1000000)⟩, ⟨568, true, (367617/1000000)⟩, ⟨456, true, (218611/1000000)⟩, ⟨236, true, (133241/1000000)⟩, ⟨567, true, (289/2000)⟩, ⟨145, false, (65091/125000)⟩, ⟨248, true, (133043/1000000)⟩, ⟨168, true, (345147/1000000)⟩, ⟨129, true, (7463/25000)⟩, ⟨189, false, (613529/1000000)⟩, ⟨257, true, (40729/250000)⟩, ⟨167, true, (159147/1000000)⟩, ⟨256, true, (4537/40000)⟩, ⟨137, true, (85657/500000)⟩, ⟨59, true, (21567/200000)⟩, ⟨789, true, (114743/1000000)⟩, ⟨149, true, (60351/500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (13183458011/25000000000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨289, false, (54587882223/62500000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨249, false, (216849619539/250000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨123, false, (524971081/800000000)⟩, ⟨89, false, (109537/125000)⟩, ⟨18, false, (749211/1000000)⟩, ⟨58, false, (109537/125000)⟩, ⟨45, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (117554155691/500000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2191732977/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5949752767/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 31, 32, 33, 35, 38, 45, 52, 53, 54, 55, 58, 59, 65, 66, 67, 69, 70, 72, 73, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 2,1, false⟩, [16, 51, 52, 32, 12, 42], ⟨127, false, (131537/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,6, false⟩, [17, 52, 53, 33, 66, 12], ⟨267, false, (206341/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,8, false⟩, [18, 53, 54, 34, 66, 20], ⟨278, true, (4071/20000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,9, false⟩, [19, 54, 55, 35, 32, 66, 44], ⟨279, false, (104117/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 3,1, false⟩, [20, 55, 56, 36, 64, 42], ⟨137, false, (93809/250000)⟩⟩, ⟨.polynomial 0, [62, 37], ⟨124, true, (758997/1000000)⟩⟩, ⟨.polynomial 71, [12, 57], ⟨128, true, (750019/1000000)⟩⟩, ⟨.polynomial 72, [14, 81, 73], ⟨24, true, (44249/125000)⟩⟩]
def state13 : List Endpoint := [⟨24, true, (44249/125000)⟩, ⟨128, true, (750019/1000000)⟩, ⟨124, true, (758997/1000000)⟩, ⟨137, false, (93809/250000)⟩, ⟨279, false, (104117/250000)⟩, ⟨278, true, (4071/20000)⟩, ⟨267, false, (206341/1000000)⟩, ⟨127, false, (131537/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 1, [83, 81, 31], ⟨45, true, (404611/1000000)⟩⟩, ⟨.polynomial 73, [83, 10, 64], ⟨48, true, (183461/500000)⟩⟩, ⟨.polynomial 74, [83, 79, 35], ⟨57, true, (661/2000)⟩⟩, ⟨.polynomial 75, [26, 80, 43], ⟨17, true, (184067/500000)⟩⟩, ⟨.polynomial 76, [60, 13, 64], ⟨17, false, (475289/1000000)⟩⟩, ⟨.polynomial 76, [61, 1, 65], ⟨78, false, (288077/1000000)⟩⟩, ⟨.polynomial 77, [38, 79, 74], ⟨123, true, (319241/1000000)⟩⟩, ⟨.polynomial 78, [81, 46, 36], ⟨245, true, (77419/200000)⟩⟩]
def state14 : List Endpoint := [⟨245, true, (77419/200000)⟩, ⟨123, true, (319241/1000000)⟩, ⟨78, false, (288077/1000000)⟩, ⟨17, false, (475289/1000000)⟩, ⟨17, true, (184067/500000)⟩, ⟨57, true, (661/2000)⟩, ⟨48, true, (183461/500000)⟩, ⟨45, true, (404611/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [61, 82, 20], ⟨147, false, (203029/500000)⟩⟩, ⟨.polynomial 80, [83, 23, 74], ⟨246, true, (336169/1000000)⟩⟩, ⟨.polynomial 80, [32, 24, 75], ⟨247, false, (155863/1000000)⟩⟩, ⟨.polynomial 81, [85, 22, 27], ⟨249, true, (101173/250000)⟩⟩, ⟨.polynomial 82, [53, 85, 30], ⟨125, true, (374759/1000000)⟩⟩, ⟨.polynomial 83, [52, 18, 41], ⟨258, true, (247707/500000)⟩⟩, ⟨.polynomial 84, [87, 28, 54], ⟨127, true, (100579/250000)⟩⟩, ⟨.polynomial 85, [88, 86, 32], ⟨129, true, (327193/1000000)⟩⟩]
def state15 : List Endpoint := [⟨129, true, (327193/1000000)⟩, ⟨127, true, (100579/250000)⟩, ⟨258, true, (247707/500000)⟩, ⟨125, true, (374759/1000000)⟩, ⟨249, true, (101173/250000)⟩, ⟨247, false, (155863/1000000)⟩, ⟨246, true, (336169/1000000)⟩, ⟨147, false, (203029/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 86, [58, 43, 76], ⟨138, true, (193409/500000)⟩⟩, ⟨.polynomial 87, [76, 27, 61], ⟨689, true, (362797/1000000)⟩⟩, ⟨.polynomial 88, [41, 27, 97, 95, 13], ⟨68, true, (89973/500000)⟩⟩, ⟨.polynomial 89, [106, 20, 105, 94, 73], ⟨28, true, (59737/500000)⟩⟩, ⟨.polynomial 7, [10, 21, 55, 93, 73], ⟨268, true, (151507/500000)⟩⟩, ⟨.polynomial 90, [14, 90, 29, 91, 24], ⟨235, true, (61777/250000)⟩⟩, ⟨.polynomial 91, [14, 67, 24, 88, 74], ⟨145, true, (135243/1000000)⟩⟩, ⟨.polynomial 10, [103, 89, 66, 90, 81], ⟨589, true, (108073/1000000)⟩⟩]
def state16 : List Endpoint := [⟨589, true, (108073/1000000)⟩, ⟨145, true, (135243/1000000)⟩, ⟨235, true, (61777/250000)⟩, ⟨268, true, (151507/500000)⟩, ⟨28, true, (59737/500000)⟩, ⟨68, true, (89973/500000)⟩, ⟨689, true, (362797/1000000)⟩, ⟨138, true, (193409/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 92, [16, 85, 11, 90, 58], ⟨259, true, (2126/15625)⟩⟩, ⟨.polynomial 93, [110, 61, 6, 98, 44], ⟨16, true, (123613/1000000)⟩⟩, ⟨.polynomial 94, [16, 62, 99, 90, 45], ⟨146, true, (44923/125000)⟩⟩, ⟨.polynomial 95, [68, 63, 100, 57, 46], ⟨156, true, (92819/500000)⟩⟩, ⟨.polynomial 19, [101, 10, 99, 64, 47], ⟨169, true, (166659/1000000)⟩⟩, ⟨.polynomial 96, [111, 14, 25, 103, 20], ⟨27, true, (176457/1000000)⟩⟩, ⟨.polynomial 97, [27, 90, 39, 43, 25], ⟨578, true, (131523/1000000)⟩⟩, ⟨.polynomial 98, [28, 90, 108, 0, 25], ⟨567, true, (29831/200000)⟩⟩]
def state17 : List Endpoint := [⟨567, true, (29831/200000)⟩, ⟨578, true, (131523/1000000)⟩, ⟨27, true, (176457/1000000)⟩, ⟨169, true, (166659/1000000)⟩, ⟨156, true, (92819/500000)⟩, ⟨146, true, (44923/125000)⟩, ⟨16, true, (123613/1000000)⟩, ⟨259, true, (2126/15625)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨567, true, (29831/200000)⟩, ⟨27, true, (176457/1000000)⟩, ⟨169, true, (166659/1000000)⟩, ⟨156, true, (92819/500000)⟩, ⟨146, true, (44923/125000)⟩, ⟨16, true, (123613/1000000)⟩, ⟨259, true, (2126/15625)⟩, ⟨589, true, (108073/1000000)⟩, ⟨145, true, (135243/1000000)⟩, ⟨235, true, (61777/250000)⟩, ⟨268, true, (151507/500000)⟩, ⟨28, true, (59737/500000)⟩, ⟨68, true, (89973/500000)⟩, ⟨689, true, (362797/1000000)⟩, ⟨138, true, (193409/500000)⟩, ⟨129, true, (327193/1000000)⟩, ⟨127, true, (100579/250000)⟩, ⟨258, true, (247707/500000)⟩, ⟨249, true, (101173/250000)⟩, ⟨247, false, (155863/1000000)⟩, ⟨246, true, (336169/1000000)⟩, ⟨245, true, (77419/200000)⟩, ⟨123, true, (319241/1000000)⟩, ⟨17, false, (475289/1000000)⟩, ⟨48, true, (183461/500000)⟩, ⟨45, true, (404611/1000000)⟩, ⟨24, true, (44249/125000)⟩, ⟨128, true, (750019/1000000)⟩, ⟨124, true, (758997/1000000)⟩, ⟨137, false, (93809/250000)⟩, ⟨279, false, (104117/250000)⟩, ⟨278, true, (4071/20000)⟩, ⟨267, false, (206341/1000000)⟩, ⟨127, false, (131537/250000)⟩, ⟨237, true, (143801/1000000)⟩, ⟨78, true, (90461/500000)⟩, ⟨157, true, (175629/1000000)⟩, ⟨267, true, (150169/1000000)⟩, ⟨268, false, (7901/20000)⟩, ⟨256, false, (338481/1000000)⟩, ⟨246, false, (49879/125000)⟩, ⟨168, false, (435211/1000000)⟩, ⟨146, false, (472533/1000000)⟩, ⟨378, true, (15313/125000)⟩, ⟨168, true, (345147/1000000)⟩, ⟨189, false, (613529/1000000)⟩, ⟨167, true, (159147/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (13183458011/25000000000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨258, false, (104836305441/125000000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨89, false, (109537/125000)⟩, ⟨18, false, (749211/1000000)⟩, ⟨58, false, (109537/125000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (117554155691/500000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (2191732977/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5949752767/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 45, 46, 51, 53, 54, 56, 57, 59, 68, 70, 72, 78, 79, 80, 82, 83, 85, 87, 88, 89, 91, 92, 93, 94, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 99, [34, 36, 16, 64, 29], ⟨257, true, (167017/1000000)⟩⟩, ⟨.polynomial 100, [69, 1, 0, 61, 33], ⟨457, true, (142501/1000000)⟩⟩, ⟨.polynomial 101, [70, 48, 18, 62, 34], ⟨147, true, (253057/1000000)⟩⟩, ⟨.polynomial 102, [71, 59, 34, 63, 35], ⟨478, true, (66829/500000)⟩⟩, ⟨.polynomial 22, [28, 63, 77, 66, 59], ⟨148, true, (172097/1000000)⟩⟩, ⟨.polynomial 23, [29, 12, 75, 67, 60], ⟨489, true, (23781/200000)⟩⟩, ⟨.polynomial 24, [80, 63, 41, 65, 60], ⟨578, true, (142921/1000000)⟩⟩, ⟨.polynomial 25, [80, 63, 19, 64, 48], ⟨78, true, (186753/1000000)⟩⟩]
def state18 : List Endpoint := [⟨78, true, (186753/1000000)⟩, ⟨578, true, (142921/1000000)⟩, ⟨489, true, (23781/200000)⟩, ⟨148, true, (172097/1000000)⟩, ⟨478, true, (66829/500000)⟩, ⟨147, true, (253057/1000000)⟩, ⟨457, true, (142501/1000000)⟩, ⟨257, true, (167017/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 103, [35, 64, 18, 65, 49], ⟨278, true, (112511/500000)⟩⟩, ⟨.polynomial 28, [81, 16, 79, 67, 54], ⟨59, true, (121579/1000000)⟩⟩, ⟨.polynomial 104, [77, 2, 54, 11, 37, 81, 33], ⟨268, true, (155719/500000)⟩⟩, ⟨.polynomial 105, [69, 22, 26, 85, 17, 84, 64], ⟨125, true, (75913/200000)⟩⟩, ⟨.polynomial 106, [17, 81, 56, 93, 24, 34, 66], ⟨236, true, (67431/500000)⟩⟩, ⟨.polynomial 107, [84, 40, 69, 93, 5, 80, 46], ⟨68, true, (91009/500000)⟩⟩, ⟨.polynomial 34, [88, 80, 21, 93, 4, 3, 67], ⟨256, true, (32083/250000)⟩⟩, ⟨.polynomial 108, [23, 81, 73, 35, 76, 82, 54], ⟨149, true, (38769/250000)⟩⟩]
def state19 : List Endpoint := [⟨149, true, (38769/250000)⟩, ⟨256, true, (32083/250000)⟩, ⟨68, true, (91009/500000)⟩, ⟨236, true, (67431/500000)⟩, ⟨125, true, (75913/200000)⟩, ⟨268, true, (155719/500000)⟩, ⟨59, true, (121579/1000000)⟩, ⟨278, true, (112511/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 109, [11, 82, 10, 83, 0, 5, 56], ⟨189, true, (23607/125000)⟩⟩, ⟨.polynomial 110, [75, 85, 1, 16, 78, 33, 47], ⟨145, true, (172797/1000000)⟩⟩, ⟨.polynomial 111, [83, 7, 21, 87, 81, 35, 68], ⟨356, true, (47973/200000)⟩⟩, ⟨.polynomial 112, [84, 10, 55, 88, 83, 46, 70], ⟨137, true, (220251/1000000)⟩⟩, ⟨.polynomial 35, [46, 84, 88, 98, 96, 29, 69], ⟨27, true, (35669/200000)⟩⟩, ⟨.polynomial 37, [77, 86, 78, 2, 65, 85, 69], ⟨167, true, (45119/250000)⟩⟩, ⟨.polynomial 113, [44, 18, 36, 90, 91, 19, 72], ⟨347, true, (122633/1000000)⟩⟩, ⟨.polynomial 40, [90, 19, 67, 91, 50, 83, 61], ⟨147, true, (289281/1000000)⟩⟩]
def state20 : List Endpoint := [⟨147, true, (289281/1000000)⟩, ⟨347, true, (122633/1000000)⟩, ⟨167, true, (45119/250000)⟩, ⟨27, true, (35669/200000)⟩, ⟨137, true, (220251/1000000)⟩, ⟨356, true, (47973/200000)⟩, ⟨145, true, (172797/1000000)⟩, ⟨189, true, (23607/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨147, true, (289281/1000000)⟩, ⟨347, true, (122633/1000000)⟩, ⟨167, true, (45119/250000)⟩, ⟨27, true, (35669/200000)⟩, ⟨137, true, (220251/1000000)⟩, ⟨145, true, (172797/1000000)⟩, ⟨189, true, (23607/125000)⟩, ⟨149, true, (38769/250000)⟩, ⟨256, true, (32083/250000)⟩, ⟨68, true, (91009/500000)⟩, ⟨236, true, (67431/500000)⟩, ⟨125, true, (75913/200000)⟩, ⟨59, true, (121579/1000000)⟩, ⟨278, true, (112511/500000)⟩, ⟨78, true, (186753/1000000)⟩, ⟨578, true, (142921/1000000)⟩, ⟨478, true, (66829/500000)⟩, ⟨457, true, (142501/1000000)⟩, ⟨169, true, (166659/1000000)⟩, ⟨156, true, (92819/500000)⟩, ⟨146, true, (44923/125000)⟩, ⟨16, true, (123613/1000000)⟩, ⟨259, true, (2126/15625)⟩, ⟨589, true, (108073/1000000)⟩, ⟨689, true, (362797/1000000)⟩, ⟨138, true, (193409/500000)⟩, ⟨129, true, (327193/1000000)⟩, ⟨249, true, (101173/250000)⟩, ⟨247, false, (155863/1000000)⟩, ⟨246, true, (336169/1000000)⟩, ⟨245, true, (77419/200000)⟩, ⟨123, true, (319241/1000000)⟩, ⟨17, false, (475289/1000000)⟩, ⟨45, true, (404611/1000000)⟩, ⟨128, true, (750019/1000000)⟩, ⟨124, true, (758997/1000000)⟩, ⟨237, true, (143801/1000000)⟩, ⟨267, true, (150169/1000000)⟩, ⟨246, false, (49879/125000)⟩, ⟨146, false, (472533/1000000)⟩, ⟨378, true, (15313/125000)⟩, ⟨168, true, (345147/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (13183458011/25000000000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨89, false, (109537/125000)⟩, ⟨18, false, (749211/1000000)⟩, ⟨58, false, (109537/125000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (117554155691/500000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 22, 26, 27, 28, 29, 30, 31, 37, 38, 39, 42, 43, 44, 45, 46, 47, 49, 51, 52, 58, 61, 64, 66, 67, 68, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 105] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 114, [54, 11, 37, 5, 61, 19, 38], ⟨157, true, (196757/1000000)⟩⟩, ⟨.polynomial 43, [32, 16, 35, 59, 63, 0, 43], ⟨257, true, (193733/1000000)⟩⟩, ⟨.polynomial 44, [68, 20, 25, 23, 14, 43, 49], ⟨156, true, (2439/12500)⟩⟩, ⟨.polynomial 115, [36, 5, 70, 3, 72, 2, 35], ⟨456, true, (248741/1000000)⟩⟩, ⟨.polynomial 116, [34, 6, 9, 41, 15, 58, 50], ⟨567, true, (150197/1000000)⟩⟩, ⟨.polynomial 46, [36, 29, 30, 64, 67, 23, 50], ⟨369, true, (12549/62500)⟩⟩, ⟨.polynomial 117, [36, 57, 11, 19, 17, 22, 52], ⟨578, true, (71951/500000)⟩⟩, ⟨.polynomial 47, [42, 57, 67, 23, 36, 58, 46], ⟨278, true, (120923/500000)⟩⟩]
def state21 : List Endpoint := [⟨278, true, (120923/500000)⟩, ⟨578, true, (71951/500000)⟩, ⟨369, true, (12549/62500)⟩, ⟨567, true, (150197/1000000)⟩, ⟨456, true, (248741/1000000)⟩, ⟨156, true, (2439/12500)⟩, ⟨257, true, (193733/1000000)⟩, ⟨157, true, (196757/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 118, [15, 0, 34, 24, 35, 59, 54], ⟨789, true, (136179/1000000)⟩⟩, ⟨.polynomial 51, [78, 76, 5], ⟨45, true, (434741/1000000)⟩⟩, ⟨.polynomial 119, [77, 59, 19], ⟨568, false, (300639/500000)⟩⟩, ⟨.polynomial 53, [32, 75, 13], ⟨17, true, (397089/1000000)⟩⟩, ⟨.polynomial 54, [60, 26, 63], ⟨17, false, (234729/500000)⟩⟩, ⟨.polynomial 54, [1, 61, 27], ⟨178, false, (165369/1000000)⟩⟩, ⟨.polynomial 56, [24, 74, 71], ⟨123, true, (160431/500000)⟩⟩, ⟨.polynomial 120, [76, 13, 32], ⟨245, true, (214617/500000)⟩⟩]
def state22 : List Endpoint := [⟨245, true, (214617/500000)⟩, ⟨123, true, (160431/500000)⟩, ⟨178, false, (165369/1000000)⟩, ⟨17, false, (234729/500000)⟩, ⟨17, true, (397089/1000000)⟩, ⟨568, false, (300639/500000)⟩, ⟨45, true, (434741/1000000)⟩, ⟨789, true, (136179/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 121, [44, 8, 32], ⟨248, true, (219641/1000000)⟩⟩, ⟨.polynomial 60, [25, 77, 14], ⟨125, true, (104113/250000)⟩⟩, ⟨.polynomial 62, [78, 55, 20], ⟨127, true, (84729/200000)⟩⟩, ⟨.polynomial 63, [79, 78, 37], ⟨129, true, (352659/1000000)⟩⟩, ⟨.polynomial 122, [1, 12, 71], ⟨128, true, (758491/1000000)⟩⟩, ⟨.polynomial 65, [22, 25, 21], ⟨134, true, (126433/200000)⟩⟩, ⟨.polynomial 123, [26, 62, 73], ⟨138, true, (87151/200000)⟩⟩, ⟨.polynomial 124, [23, 39, 9], ⟨148, true, (25757/100000)⟩⟩]
def state23 : List Endpoint := [⟨148, true, (25757/100000)⟩, ⟨138, true, (87151/200000)⟩, ⟨134, true, (126433/200000)⟩, ⟨128, true, (758491/1000000)⟩, ⟨129, true, (352659/1000000)⟩, ⟨127, true, (84729/200000)⟩, ⟨125, true, (104113/250000)⟩, ⟨248, true, (219641/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨148, true, (25757/100000)⟩, ⟨138, true, (87151/200000)⟩, ⟨134, true, (126433/200000)⟩, ⟨128, true, (758491/1000000)⟩, ⟨129, true, (352659/1000000)⟩, ⟨127, true, (84729/200000)⟩, ⟨125, true, (104113/250000)⟩, ⟨248, true, (219641/1000000)⟩, ⟨245, true, (214617/500000)⟩, ⟨123, true, (160431/500000)⟩, ⟨17, false, (234729/500000)⟩, ⟨17, true, (397089/1000000)⟩, ⟨568, false, (300639/500000)⟩, ⟨45, true, (434741/1000000)⟩, ⟨789, true, (136179/1000000)⟩, ⟨278, true, (120923/500000)⟩, ⟨578, true, (71951/500000)⟩, ⟨369, true, (12549/62500)⟩, ⟨567, true, (150197/1000000)⟩, ⟨147, true, (289281/1000000)⟩, ⟨347, true, (122633/1000000)⟩, ⟨167, true, (45119/250000)⟩, ⟨27, true, (35669/200000)⟩, ⟨145, true, (172797/1000000)⟩, ⟨189, true, (23607/125000)⟩, ⟨256, true, (32083/250000)⟩, ⟨68, true, (91009/500000)⟩, ⟨59, true, (121579/1000000)⟩, ⟨78, true, (186753/1000000)⟩, ⟨146, true, (44923/125000)⟩, ⟨16, true, (123613/1000000)⟩, ⟨259, true, (2126/15625)⟩, ⟨589, true, (108073/1000000)⟩, ⟨246, true, (336169/1000000)⟩, ⟨237, true, (143801/1000000)⟩, ⟨246, false, (49879/125000)⟩, ⟨358, false, (13183458011/25000000000)⟩, ⟨345, false, (2808267023/5000000000)⟩, ⟨128, false, (416598493/500000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨89, false, (109537/125000)⟩, ⟨18, false, (749211/1000000)⟩, ⟨58, false, (109537/125000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (117554155691/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 26, 27, 29, 30, 32, 33, 36, 38, 44, 45, 46, 47, 53, 60, 62, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 125, [18, 16, 43], ⟨568, true, (387099/1000000)⟩⟩, ⟨.polynomial 67, [22, 45, 44], ⟨168, true, (91619/250000)⟩⟩, ⟨.polynomial 70, [4], ⟨145, false, (73567/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [45, 2, 29, 61, 30, 57], ⟨69, true, (49453/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [46, 3, 30, 62, 44, 36], ⟨689, false, (57883/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,1, false⟩, [15, 26, 60, 35, 15], ⟨16, false, (97991/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 0,8, false⟩, [16, 27, 61, 36, 62, 34], ⟨68, true, (37331/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [17, 28, 62, 37, 67, 16, 41], ⟨236, true, (37879/250000)⟩⟩]
def state24 : List Endpoint := [⟨236, true, (37879/250000)⟩, ⟨68, true, (37331/200000)⟩, ⟨16, false, (97991/500000)⟩, ⟨689, false, (57883/100000)⟩, ⟨69, true, (49453/500000)⟩, ⟨145, false, (73567/200000)⟩, ⟨168, true, (91619/250000)⟩, ⟨568, true, (387099/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 2,7, false⟩, [18, 29, 63, 38, 30, 13], ⟨267, true, (76243/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,7, true⟩, [19, 30, 64, 39, 68, 28], ⟨467, true, (93059/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [51, 8, 3, 40, 51], ⟨68, false, (129561/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [52, 9, 4, 41, 24, 34, 59], ⟨456, true, (140021/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [53, 10, 5, 42, 66, 36], ⟨689, true, (9663/25000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 5,8, true⟩, [54, 57, 41, 24, 70, 59], ⟨578, true, (144751/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [53, 43, 65, 47, 21, 17], ⟨268, true, (315503/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [54, 44, 66, 48, 53, 15], ⟨168, false, (198057/500000)⟩⟩]
def state25 : List Endpoint := [⟨168, false, (198057/500000)⟩, ⟨268, true, (315503/1000000)⟩, ⟨578, true, (144751/1000000)⟩, ⟨689, true, (9663/25000)⟩, ⟨456, true, (140021/500000)⟩, ⟨68, false, (129561/500000)⟩, ⟨467, true, (93059/1000000)⟩, ⟨267, true, (76243/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 4,5, false⟩, [51, 6, 7, 68, 24, 4], ⟨457, true, (16537/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [55, 15, 2, 68, 55], ⟨268, false, (373721/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,1, false⟩, [56, 16, 3, 69, 24, 64], ⟨156, true, (41883/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [57, 17, 4, 70, 50, 64, 51], ⟨569, true, (113623/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [58, 18, 5, 71, 24, 44], ⟨169, true, (88097/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 3,8, false⟩, [59, 65, 36, 26, 74, 22], ⟨378, true, (136863/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [59, 5, 71, 42, 14, 55, 47], ⟨267, true, (42393/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 6,9, true⟩, [59, 9, 1, 72, 40, 3, 10], ⟨679, true, (7427/40000)⟩⟩]
def state26 : List Endpoint := [⟨679, true, (7427/40000)⟩, ⟨267, true, (42393/250000)⟩, ⟨378, true, (136863/1000000)⟩, ⟨169, true, (88097/500000)⟩, ⟨569, true, (113623/1000000)⟩, ⟨156, true, (41883/200000)⟩, ⟨268, false, (373721/1000000)⟩, ⟨457, true, (16537/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨679, true, (7427/40000)⟩, ⟨267, true, (42393/250000)⟩, ⟨169, true, (88097/500000)⟩, ⟨156, true, (41883/200000)⟩, ⟨268, false, (373721/1000000)⟩, ⟨168, false, (198057/500000)⟩, ⟨268, true, (315503/1000000)⟩, ⟨456, true, (140021/500000)⟩, ⟨68, false, (129561/500000)⟩, ⟨467, true, (93059/1000000)⟩, ⟨68, true, (37331/200000)⟩, ⟨16, false, (97991/500000)⟩, ⟨689, false, (57883/100000)⟩, ⟨69, true, (49453/500000)⟩, ⟨145, false, (73567/200000)⟩, ⟨168, true, (91619/250000)⟩, ⟨128, true, (758491/1000000)⟩, ⟨248, true, (219641/1000000)⟩, ⟨568, false, (300639/500000)⟩, ⟨789, true, (136179/1000000)⟩, ⟨167, true, (45119/250000)⟩, ⟨256, true, (32083/250000)⟩, ⟨59, true, (121579/1000000)⟩, ⟨124, false, (174583/200000)⟩, ⟨18, false, (749211/1000000)⟩, ⟨58, false, (109537/125000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 3, 5, 6, 8, 9, 12, 13, 14, 17, 18, 19, 20, 21, 22, 27, 31, 36, 38, 45, 49, 51, 63, 65, 66, 67, 68, 69, 71, 74, 75, 76, 79, 80, 82] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 0,1, false⟩, [5, 26, 27, 20, 11, 24], ⟨17, false, (443423/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, false⟩, [6, 27, 28, 21, 35, 11], ⟨78, true, (5169/25000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,6, false⟩, [7, 28, 29, 22, 33, 6], ⟨267, false, (88201/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,8, false⟩, [8, 29, 30, 23, 19, 9], ⟨278, true, (252153/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,6, true⟩, [9, 30, 31, 24, 7, 22], ⟨567, false, (10791/40000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 6,9, false⟩, [10, 31, 32, 25, 7, 17], ⟨679, false, (265667/1000000)⟩⟩, ⟨.polynomial 126, [31, 41, 16], ⟨568, false, (596641/1000000)⟩⟩, ⟨.polynomial 75, [6, 40, 27], ⟨16, false, (169947/1000000)⟩⟩]
def state27 : List Endpoint := [⟨16, false, (169947/1000000)⟩, ⟨568, false, (596641/1000000)⟩, ⟨679, false, (265667/1000000)⟩, ⟨567, false, (10791/40000)⟩, ⟨278, true, (252153/1000000)⟩, ⟨267, false, (88201/500000)⟩, ⟨78, true, (5169/25000)⟩, ⟨17, false, (443423/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 127, [41, 21, 8], ⟨79, true, (377581/1000000)⟩⟩, ⟨.polynomial 128, [7, 0, 28], ⟨89, true, (18013/25000)⟩⟩, ⟨.polynomial 80, [42, 11, 19], ⟨246, true, (355631/1000000)⟩⟩, ⟨.polynomial 84, [42, 12, 31], ⟨127, true, (55381/125000)⟩⟩, ⟨.polynomial 129, [0, 8, 39], ⟨128, true, (788201/1000000)⟩⟩, ⟨.polynomial 130, [48, 3, 35, 23, 38], ⟨69, true, (25591/250000)⟩⟩, ⟨.polynomial 7, [3, 1, 31, 45, 37], ⟨268, true, (172259/500000)⟩⟩, ⟨.polynomial 131, [22, 43, 44, 18, 29], ⟨569, true, (123749/1000000)⟩⟩]
def state28 : List Endpoint := [⟨569, true, (123749/1000000)⟩, ⟨268, true, (172259/500000)⟩, ⟨69, true, (25591/250000)⟩, ⟨128, true, (788201/1000000)⟩, ⟨127, true, (55381/125000)⟩, ⟨246, true, (355631/1000000)⟩, ⟨89, true, (18013/25000)⟩, ⟨79, true, (377581/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨569, true, (123749/1000000)⟩, ⟨268, true, (172259/500000)⟩, ⟨69, true, (25591/250000)⟩, ⟨16, false, (169947/1000000)⟩, ⟨568, false, (596641/1000000)⟩, ⟨679, false, (265667/1000000)⟩, ⟨567, false, (10791/40000)⟩, ⟨267, false, (88201/500000)⟩, ⟨267, true, (42393/250000)⟩, ⟨68, false, (129561/500000)⟩, ⟨168, true, (91619/250000)⟩, ⟨167, true, (45119/250000)⟩, ⟨256, true, (32083/250000)⟩, ⟨678, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 8, 9, 10, 11, 13, 17, 24, 31, 36, 37, 42, 46, 47, 49, 51] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 132, [17, 8, 16, 12, 6], ⟨26, true, (12837/125000)⟩⟩, ⟨.polynomial 133, [0, 12, 17, 16, 8], ⟨16, true, (154097/1000000)⟩⟩, ⟨.polynomial 133, [5, 9, 18, 17, 13], ⟨26, false, (29547/250000)⟩⟩, ⟨.polynomial 134, [1, 17, 5, 18, 0], ⟨169, true, (50451/250000)⟩⟩, ⟨.polynomial 135, [3, 17, 20, 5, 11], ⟨68, true, (235773/1000000)⟩⟩, ⟨.polynomial 136, [2, 10, 21, 19, 13], ⟨69, false, (1677/12500)⟩⟩, ⟨.polynomial 137, [9, 10, 23, 16, 1], ⟨156, false, (285509/1000000)⟩⟩, ⟨.polynomial 138, [24, 3, 5, 7, 0], ⟨69, true, (5301/40000)⟩⟩]
def state29 : List Endpoint := [⟨69, true, (5301/40000)⟩, ⟨156, false, (285509/1000000)⟩, ⟨69, false, (1677/12500)⟩, ⟨68, true, (235773/1000000)⟩, ⟨169, true, (50451/250000)⟩, ⟨26, false, (29547/250000)⟩, ⟨16, true, (154097/1000000)⟩, ⟨26, true, (12837/125000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 138, [2, 1, 25, 4, 8], ⟨16, false, (157869/1000000)⟩⟩, ⟨.polynomial 139, [3, 15, 25, 9, 26], ⟨679, false, (16589/62500)⟩⟩, ⟨.polynomial 18, [8, 23, 26, 20, 19], ⟨167, true, (37367/200000)⟩⟩, ⟨.polynomial 140, [27, 7, 3, 0, 1], ⟨16, true, (81997/500000)⟩⟩]
def state30 : List Endpoint := [⟨16, true, (81997/500000)⟩, ⟨167, true, (37367/200000)⟩, ⟨679, false, (16589/62500)⟩, ⟨16, false, (157869/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  exact false_of_endpoints (index := areaIndex (0,1,6))
    (l := 0) (u := 3) (low := (81997/500000)) (high := (157869/1000000))
    hstate30 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRmpppmmmp.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmmpp
