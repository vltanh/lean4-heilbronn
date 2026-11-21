module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmmpmpmp

/-! The scalar contradiction of the BC/FS route Rmmmpmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmpmpmpm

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

open MixedSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-20969103913/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-5744513273/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-8067724727/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-46206791753/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-122203965883/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((32380203179/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-29730986923/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-86546960337/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-4349785461/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-9910038591/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((58642656077/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb17 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb18 := (Bracket.fact (0,4,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨469, false, (653995560651/1000000000000)⟩, ⟨149, false, (243486948913/500000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨389, false, (64952274737/100000000000)⟩, ⟨139, false, (10299540839/15625000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨349, false, (159114809419/200000000000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨125, false, (16259619137/20000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨235, false, (370631/500000)⟩, ⟨234, false, (302564246219/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨18, false, (749141/1000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨34, false, (191252545579/250000000000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨24, false, (302815037333/500000000000)⟩, ⟨23, false, (4029870863/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (136919034293/1000000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (5920412627/12500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (73520263449/500000000000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (1965803897/6250000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (313803267129/1000000000000)⟩, ⟨27, true, (4660048449/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (101928118297/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((101928118297/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (127204028903/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((127204028903/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (653995560651/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((653995560651/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (243486948913/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((243486948913/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (131235210881/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((131235210881/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (64952274737/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((64952274737/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (10299540839/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((10299540839/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (370631/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((370631/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (216351/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((216351/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (159114809419/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((159114809419/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (412920853623/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((412920853623/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (83361088049/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((83361088049/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (16259619137/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((16259619137/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (437929/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((437929/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (27103654023/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((27103654023/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (324132005371/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((324132005371/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (370631/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((370631/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (302564246219/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((302564246219/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (218650750669/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((218650750669/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (749141/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((749141/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (109325649053/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((109325649053/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (123623129091/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((123623129091/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (416465434353/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((416465434353/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (138191/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((138191/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2049095667/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2049095667/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (162077404491/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((162077404491/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (216351/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((216351/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (191252545579/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((191252545579/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (314642661/500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((314642661/500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (302815037333/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((302815037333/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (4029870863/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((4029870863/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (136919034293/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-136919034293/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (5920412627/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-5920412627/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (73520263449/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-73520263449/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (118764789119/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-118764789119/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (33649/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-33649/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (1965803897/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-1965803897/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (259264254913/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-259264254913/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (313803267129/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-313803267129/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (4660048449/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmp.Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-4660048449/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (-1,[156, 28]), (1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 4 7 0 1 8 9
def clause : Clause := [[(-1,[18, 479]), (1,[189, 47]), (-1,[89, 147]), (-1,[19, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.supportPent (9,5,4,8,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [[(1,[356, 389]), (-1,[358, 369]), (-1,[359, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(-1,[36, 569]), (-1,[56, 369]), (1,[69, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [[(1,[346, 89]), (-1,[469, 38]), (-1,[369, 48]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (1,[689, 35]), (-1,[389, 56]), (-1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,3,4,8,9⟩
def clause : Clause := [[(1,[346, 689]), (-1,[368, 469]), (-1,[369, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 3 7 0 4 1 9
def clause : Clause := [[(-1,[14, 379]), (-1,[149, 37]), (-1,[19, 347]), (1,[49, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 5 7 0 2 3 6
def clause : Clause := [[(-1,[23, 567]), (-1,[236, 57]), (-1,[36, 257]), (1,[26, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 2 6 0 3 1 7
def clause : Clause := [[(-1,[13, 267]), (-1,[137, 26]), (-1,[17, 236]), (1,[37, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C128

namespace C129
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨6,2,3,5,9⟩
def clause : Clause := [[(-1,[236, 569]), (-1,[256, 369]), (1,[269, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 2 6 0 1 7 8
def clause : Clause := [[(-1,[17, 268]), (-1,[178, 26]), (1,[78, 126]), (-1,[18, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (-1,[379, 25]), (1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C66.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C67.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C68.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    signed_clause hs C128.terms (by
      have h := p.upper_area.1
      norm_num [C128.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [88, 78, 63], ⟨25, true, (349/1250)⟩⟩, ⟨.polynomial 1, [29, 85, 80], ⟨356, false, (123351/250000)⟩⟩, ⟨.polynomial 2, [23, 81, 75], ⟨568, false, (251303/500000)⟩⟩, ⟨.polynomial 3, [71, 67, 50], ⟨245, true, (322919/1000000)⟩⟩, ⟨.polynomial 4, [60, 53, 45], ⟨349, true, (4163/12500)⟩⟩, ⟨.polynomial 5, [91, 79, 90, 81, 31], ⟨15, true, (110401/1000000)⟩⟩, ⟨.polynomial 6, [92, 79, 89, 85, 27], ⟨36, true, (51731/500000)⟩⟩, ⟨.polynomial 7, [98, 68, 97, 73, 21], ⟨29, true, (26083/250000)⟩⟩]
def state0 : List Endpoint := [⟨29, true, (26083/250000)⟩, ⟨36, true, (51731/500000)⟩, ⟨15, true, (110401/1000000)⟩, ⟨349, true, (4163/12500)⟩, ⟨245, true, (322919/1000000)⟩, ⟨568, false, (251303/500000)⟩, ⟨356, false, (123351/250000)⟩, ⟨25, true, (349/1250)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [77, 72, 76, 73, 23], ⟨126, true, (112281/1000000)⟩⟩, ⟨.polynomial 9, [77, 71, 75, 73, 24], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [102, 63, 96, 80, 27], ⟨38, true, (49369/500000)⟩⟩, ⟨.polynomial 11, [97, 66, 0, 69, 40], ⟨358, true, (101739/1000000)⟩⟩, ⟨.polynomial 12, [99, 64, 5, 69, 39], ⟨346, true, (30207/250000)⟩⟩, ⟨.polynomial 13, [99, 65, 6, 67, 40], ⟨356, true, (8757/50000)⟩⟩, ⟨.polynomial 14, [86, 69, 84, 71, 32], ⟨138, true, (7243/62500)⟩⟩, ⟨.polynomial 15, [72, 56, 10, 58, 18], ⟨347, true, (154327/1000000)⟩⟩]
def state1 : List Endpoint := [⟨347, true, (154327/1000000)⟩, ⟨138, true, (7243/62500)⟩, ⟨356, true, (8757/50000)⟩, ⟨346, true, (30207/250000)⟩, ⟨358, true, (101739/1000000)⟩, ⟨38, true, (49369/500000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (112281/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [102, 53, 94, 2, 38], ⟨357, true, (8173/50000)⟩⟩, ⟨.polynomial 17, [96, 5, 94, 3, 45], ⟨568, true, (173251/1000000)⟩⟩, ⟨.polynomial 18, [96, 0, 95, 55, 40], ⟨578, true, (32621/200000)⟩⟩, ⟨.polynomial 19, [104, 61, 93, 76, 25], ⟨14, true, (185113/1000000)⟩⟩, ⟨.polynomial 20, [13, 60, 99, 72, 18], ⟨16, true, (111091/1000000)⟩⟩, ⟨.polynomial 21, [10, 66, 98, 76, 45], ⟨358, true, (106699/1000000)⟩⟩, ⟨.polynomial 22, [14, 64, 96, 88, 45], ⟨129, true, (22487/200000)⟩⟩, ⟨.polynomial 23, [89, 56, 13, 64, 25], ⟨279, true, (117337/1000000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (117337/1000000)⟩, ⟨129, true, (22487/200000)⟩, ⟨358, true, (106699/1000000)⟩, ⟨16, true, (111091/1000000)⟩, ⟨14, true, (185113/1000000)⟩, ⟨578, true, (32621/200000)⟩, ⟨568, true, (173251/1000000)⟩, ⟨357, true, (8173/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [93, 102, 67, 23, 91, 18, 49], ⟨127, true, (951/6250)⟩⟩, ⟨.polynomial 25, [82, 104, 77, 107, 12, 19, 53], ⟨146, true, (24819/125000)⟩⟩, ⟨.polynomial 26, [83, 104, 69, 112, 10, 20, 51], ⟨137, true, (182261/1000000)⟩⟩, ⟨.polynomial 27, [79, 104, 77, 21, 12, 106, 55], ⟨168, true, (24761/200000)⟩⟩, ⟨.polynomial 28, [70, 117, 5, 109, 94, 7, 42], ⟨69, true, (8179/62500)⟩⟩, ⟨.polynomial 29, [83, 102, 69, 18, 81, 106, 49], ⟨356, true, (7269/40000)⟩⟩, ⟨.polynomial 30, [115, 94, 82, 29, 23, 95, 47], ⟨16, true, (113933/1000000)⟩⟩, ⟨.polynomial 31, [112, 16, 104, 88, 111, 83, 58], ⟨468, true, (124793/1000000)⟩⟩]
def state3 : List Endpoint := [⟨468, true, (124793/1000000)⟩, ⟨16, true, (113933/1000000)⟩, ⟨356, true, (7269/40000)⟩, ⟨69, true, (8179/62500)⟩, ⟨168, true, (24761/200000)⟩, ⟨137, true, (182261/1000000)⟩, ⟨146, true, (24819/125000)⟩, ⟨127, true, (951/6250)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [111, 17, 105, 86, 109, 84, 29], ⟨13, true, (280383/1000000)⟩⟩, ⟨.polynomial 33, [29, 85, 97, 90, 101, 87, 49], ⟨456, true, (7297/40000)⟩⟩, ⟨.polynomial 34, [102, 7, 94, 91, 101, 86, 50], ⟨467, true, (33581/250000)⟩⟩, ⟨.polynomial 35, [77, 106, 12, 22, 101, 87, 49], ⟨369, true, (23999/200000)⟩⟩, ⟨.polynomial 36, [35, 79, 99, 16, 114, 105, 40], ⟨27, true, (87061/500000)⟩⟩, ⟨.polynomial 37, [116, 80, 74, 17, 115, 11, 41], ⟨67, true, (117399/1000000)⟩⟩, ⟨.polynomial 38, [18, 19, 81, 115, 113, 83, 38], ⟨47, true, (25357/200000)⟩⟩, ⟨.polynomial 39, [84, 114, 116, 82, 119, 78, 64], ⟨178, true, (71839/500000)⟩⟩]
def state4 : List Endpoint := [⟨178, true, (71839/500000)⟩, ⟨47, true, (25357/200000)⟩, ⟨67, true, (117399/1000000)⟩, ⟨27, true, (87061/500000)⟩, ⟨369, true, (23999/200000)⟩, ⟨467, true, (33581/250000)⟩, ⟨456, true, (7297/40000)⟩, ⟨13, true, (280383/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨178, true, (71839/500000)⟩, ⟨47, true, (25357/200000)⟩, ⟨67, true, (117399/1000000)⟩, ⟨27, true, (87061/500000)⟩, ⟨369, true, (23999/200000)⟩, ⟨467, true, (33581/250000)⟩, ⟨456, true, (7297/40000)⟩, ⟨13, true, (280383/1000000)⟩, ⟨468, true, (124793/1000000)⟩, ⟨16, true, (113933/1000000)⟩, ⟨356, true, (7269/40000)⟩, ⟨69, true, (8179/62500)⟩, ⟨168, true, (24761/200000)⟩, ⟨146, true, (24819/125000)⟩, ⟨127, true, (951/6250)⟩, ⟨279, true, (117337/1000000)⟩, ⟨129, true, (22487/200000)⟩, ⟨358, true, (106699/1000000)⟩, ⟨14, true, (185113/1000000)⟩, ⟨578, true, (32621/200000)⟩, ⟨357, true, (8173/50000)⟩, ⟨138, true, (7243/62500)⟩, ⟨346, true, (30207/250000)⟩, ⟨38, true, (49369/500000)⟩, ⟨126, true, (112281/1000000)⟩, ⟨29, true, (26083/250000)⟩, ⟨36, true, (51731/500000)⟩, ⟨15, true, (110401/1000000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨389, false, (64952274737/100000000000)⟩, ⟨139, false, (10299540839/15625000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨349, false, (159114809419/200000000000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨125, false, (16259619137/20000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨235, false, (370631/500000)⟩, ⟨234, false, (302564246219/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨18, false, (749141/1000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨24, false, (302815037333/500000000000)⟩, ⟨23, false, (4029870863/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (5920412627/12500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 23, 25, 27, 29, 31, 32, 33, 34, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 94, 95, 97, 98, 99, 100, 103, 104, 106, 108, 109, 110, 111, 113, 114, 117, 118, 121, 126, 129, 130, 131, 132] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [85, 58, 66, 80, 16, 5, 39], ⟨167, true, (50963/500000)⟩⟩, ⟨.polynomial 41, [67, 80, 17, 9, 84, 13, 41], ⟨689, true, (72579/500000)⟩⟩, ⟨.polynomial 42, [95, 61, 29, 74, 9, 62, 36], ⟨79, true, (4663/40000)⟩⟩, ⟨.polynomial 43, [6, 94, 84], ⟨25, true, (180061/500000)⟩⟩, ⟨.polynomial 44, [30, 96, 26], ⟨34, true, (31729/100000)⟩⟩, ⟨.polynomial 45, [59, 96, 25], ⟨37, false, (38059/62500)⟩⟩, ⟨.polynomial 46, [32, 15, 80], ⟨13, true, (62079/200000)⟩⟩, ⟨.polynomial 47, [33, 18, 11], ⟨39, true, (354321/1000000)⟩⟩]
def state5 : List Endpoint := [⟨39, true, (354321/1000000)⟩, ⟨13, true, (62079/200000)⟩, ⟨37, false, (38059/62500)⟩, ⟨34, true, (31729/100000)⟩, ⟨25, true, (180061/500000)⟩, ⟨79, true, (4663/40000)⟩, ⟨689, true, (72579/500000)⟩, ⟨167, true, (50963/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [9, 99, 78], ⟨45, true, (62557/200000)⟩⟩, ⟨.polynomial 49, [101, 97, 17], ⟨48, true, (310793/1000000)⟩⟩, ⟨.polynomial 50, [101, 12, 72], ⟨56, true, (303399/1000000)⟩⟩, ⟨.polynomial 51, [20, 99, 23], ⟨18, true, (165369/500000)⟩⟩, ⟨.polynomial 52, [99, 94, 22], ⟨235, true, (14709/40000)⟩⟩, ⟨.polynomial 53, [100, 37, 87], ⟨123, true, (298281/1000000)⟩⟩, ⟨.polynomial 54, [98, 96, 20], ⟨245, true, (14737/40000)⟩⟩, ⟨.polynomial 55, [99, 95, 20], ⟨247, true, (80081/250000)⟩⟩]
def state6 : List Endpoint := [⟨247, true, (80081/250000)⟩, ⟨245, true, (14737/40000)⟩, ⟨123, true, (298281/1000000)⟩, ⟨235, true, (14709/40000)⟩, ⟨18, true, (165369/500000)⟩, ⟨56, true, (303399/1000000)⟩, ⟨48, true, (310793/1000000)⟩, ⟨45, true, (62557/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [97, 30, 80], ⟨125, true, (4227/12500)⟩⟩, ⟨.polynomial 57, [98, 32, 77], ⟨259, true, (303337/1000000)⟩⟩, ⟨.polynomial 58, [38, 90, 78], ⟨359, true, (17473/50000)⟩⟩, ⟨.polynomial 59, [83, 81, 18], ⟨156, true, (143963/500000)⟩⟩, ⟨.polynomial 60, [84, 39, 20], ⟨158, true, (399783/1000000)⟩⟩, ⟨.polynomial 61, [5, 77], ⟨47, true, (130687/1000000)⟩⟩, ⟨.polynomial 62, [15, 16], ⟨17, true, (125631/1000000)⟩⟩, ⟨.polynomial 63, [84, 71], ⟨59, true, (72069/500000)⟩⟩]
def state7 : List Endpoint := [⟨59, true, (72069/500000)⟩, ⟨17, true, (125631/1000000)⟩, ⟨47, true, (130687/1000000)⟩, ⟨158, true, (399783/1000000)⟩, ⟨156, true, (143963/500000)⟩, ⟨359, true, (17473/50000)⟩, ⟨259, true, (303337/1000000)⟩, ⟨125, true, (4227/12500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [11, 65], ⟨234, true, (119699/1000000)⟩⟩, ⟨.polynomial 65, [6, 56], ⟨589, true, (6379/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [81, 107, 117, 29, 123, 80], ⟨37, false, (59587/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [82, 108, 118, 30, 84, 70], ⟨237, false, (56981/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [83, 109, 119, 31, 84, 69], ⟨247, false, (575559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [84, 110, 120, 32, 20, 14], ⟨457, true, (100673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [84, 40, 19, 56, 23, 57], ⟨16, true, (122019/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [85, 41, 20, 57, 21, 107, 100], ⟨468, true, (69367/500000)⟩⟩]
def state8 : List Endpoint := [⟨468, true, (69367/500000)⟩, ⟨16, true, (122019/1000000)⟩, ⟨457, true, (100673/1000000)⟩, ⟨247, false, (575559/1000000)⟩, ⟨237, false, (56981/100000)⟩, ⟨37, false, (59587/100000)⟩, ⟨589, true, (6379/50000)⟩, ⟨234, true, (119699/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [85, 106, 1, 58, 27, 109], ⟨346, true, (7583/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [86, 107, 2, 59, 123, 50, 12], ⟨568, true, (237719/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [85, 4, 125, 12, 123, 100, 97], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [83, 97, 37, 126, 86, 127], ⟨47, false, (412971/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [84, 98, 38, 127, 31, 114, 3], ⟨347, true, (40333/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [85, 99, 39, 128, 130, 47], ⟨357, true, (164699/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [86, 100, 40, 129, 28, 107, 6], ⟨478, true, (142561/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [86, 5, 127, 28, 132, 62], ⟨36, true, (108047/1000000)⟩⟩]
def state9 : List Endpoint := [⟨36, true, (108047/1000000)⟩, ⟨478, true, (142561/1000000)⟩, ⟨357, true, (164699/1000000)⟩, ⟨347, true, (40333/250000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨568, true, (237719/1000000)⟩, ⟨346, true, (7583/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨36, true, (108047/1000000)⟩, ⟨478, true, (142561/1000000)⟩, ⟨357, true, (164699/1000000)⟩, ⟨347, true, (40333/250000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨568, true, (237719/1000000)⟩, ⟨346, true, (7583/62500)⟩, ⟨468, true, (69367/500000)⟩, ⟨457, true, (100673/1000000)⟩, ⟨247, false, (575559/1000000)⟩, ⟨237, false, (56981/100000)⟩, ⟨37, false, (59587/100000)⟩, ⟨589, true, (6379/50000)⟩, ⟨234, true, (119699/1000000)⟩, ⟨59, true, (72069/500000)⟩, ⟨17, true, (125631/1000000)⟩, ⟨47, true, (130687/1000000)⟩, ⟨156, true, (143963/500000)⟩, ⟨259, true, (303337/1000000)⟩, ⟨125, true, (4227/12500)⟩, ⟨247, true, (80081/250000)⟩, ⟨245, true, (14737/40000)⟩, ⟨123, true, (298281/1000000)⟩, ⟨235, true, (14709/40000)⟩, ⟨18, true, (165369/500000)⟩, ⟨56, true, (303399/1000000)⟩, ⟨48, true, (310793/1000000)⟩, ⟨39, true, (354321/1000000)⟩, ⟨13, true, (62079/200000)⟩, ⟨25, true, (180061/500000)⟩, ⟨79, true, (4663/40000)⟩, ⟨689, true, (72579/500000)⟩, ⟨369, true, (23999/200000)⟩, ⟨356, true, (7269/40000)⟩, ⟨168, true, (24761/200000)⟩, ⟨146, true, (24819/125000)⟩, ⟨127, true, (951/6250)⟩, ⟨279, true, (117337/1000000)⟩, ⟨129, true, (22487/200000)⟩, ⟨358, true, (106699/1000000)⟩, ⟨14, true, (185113/1000000)⟩, ⟨138, true, (7243/62500)⟩, ⟨38, true, (49369/500000)⟩, ⟨126, true, (112281/1000000)⟩, ⟨29, true, (26083/250000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨139, false, (10299540839/15625000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨349, false, (159114809419/200000000000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨125, false, (16259619137/20000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨235, false, (370631/500000)⟩, ⟨234, false, (302564246219/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨18, false, (749141/1000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (5920412627/12500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 36, 37, 38, 44, 50, 52, 53, 54, 55, 56, 57, 58, 61, 63, 64, 65, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 100, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 134, 135, 136, 137] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [64, 6, 97, 26, 105, 24, 96], ⟨236, true, (30553/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [65, 7, 98, 27, 72, 41], ⟨356, false, (218081/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [66, 8, 99, 28, 64, 15], ⟨689, false, (464639/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [62, 88, 47, 2, 25, 92, 85], ⟨456, true, (48841/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [63, 89, 48, 3, 25, 7, 83], ⟨467, true, (137447/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [64, 90, 49, 4, 43, 88, 10], ⟨679, true, (101217/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [17, 90, 96, 5, 109, 35, 22], ⟨16, true, (3387/25000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,9, true⟩, [18, 91, 97, 6, 52, 35, 38], ⟨69, true, (147759/1000000)⟩⟩]
def state10 : List Endpoint := [⟨69, true, (147759/1000000)⟩, ⟨16, true, (3387/25000)⟩, ⟨679, true, (101217/1000000)⟩, ⟨467, true, (137447/1000000)⟩, ⟨456, true, (48841/250000)⟩, ⟨689, false, (464639/1000000)⟩, ⟨356, false, (218081/500000)⟩, ⟨236, true, (30553/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [66, 4, 100, 102, 103, 28], ⟨126, true, (57733/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [67, 5, 101, 103, 102, 28], ⟨269, true, (134423/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [68, 6, 102, 104, 66, 90], ⟨469, false, (627223/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 47, 2, 105, 107, 98, 53], ⟨368, true, (47727/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [22, 7, 102, 106, 51, 90, 17], ⟨169, true, (140259/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [68, 89, 50, 104, 27, 102, 101], ⟨347, true, (81569/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [66, 91, 97, 0, 43, 55, 112], ⟨17, true, (6459/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [67, 92, 98, 1, 38, 110, 54], ⟨127, true, (18163/100000)⟩⟩]
def state11 : List Endpoint := [⟨127, true, (18163/100000)⟩, ⟨17, true, (6459/50000)⟩, ⟨347, true, (81569/500000)⟩, ⟨169, true, (140259/1000000)⟩, ⟨368, true, (47727/500000)⟩, ⟨469, false, (627223/1000000)⟩, ⟨269, true, (134423/1000000)⟩, ⟨126, true, (57733/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [66, 89, 99, 18, 101, 34, 3], ⟨167, true, (31989/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 93, 96, 26, 118, 43, 10], ⟨67, true, (138421/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [66, 94, 97, 27, 45, 117, 43], ⟨78, true, (95627/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [67, 95, 98, 28, 26, 53, 104], ⟨367, true, (113737/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [68, 96, 99, 29, 28, 26, 55], ⟨678, true, (146631/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [10, 15, 98, 16, 114, 11], ⟨279, true, (32981/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [69, 5, 96, 98, 111, 110, 29], ⟨347, true, (4393/25000)⟩⟩, ⟨.polynomial 66, [3, 97], ⟨35, true, (713587/1000000)⟩⟩]
def state12 : List Endpoint := [⟨35, true, (713587/1000000)⟩, ⟨347, true, (4393/25000)⟩, ⟨279, true, (32981/250000)⟩, ⟨678, true, (146631/1000000)⟩, ⟨367, true, (113737/1000000)⟩, ⟨78, true, (95627/250000)⟩, ⟨67, true, (138421/1000000)⟩, ⟨167, true, (31989/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨35, true, (713587/1000000)⟩, ⟨347, true, (4393/25000)⟩, ⟨279, true, (32981/250000)⟩, ⟨678, true, (146631/1000000)⟩, ⟨367, true, (113737/1000000)⟩, ⟨78, true, (95627/250000)⟩, ⟨67, true, (138421/1000000)⟩, ⟨167, true, (31989/250000)⟩, ⟨127, true, (18163/100000)⟩, ⟨17, true, (6459/50000)⟩, ⟨368, true, (47727/500000)⟩, ⟨269, true, (134423/1000000)⟩, ⟨69, true, (147759/1000000)⟩, ⟨16, true, (3387/25000)⟩, ⟨679, true, (101217/1000000)⟩, ⟨467, true, (137447/1000000)⟩, ⟨456, true, (48841/250000)⟩, ⟨689, false, (464639/1000000)⟩, ⟨356, false, (218081/500000)⟩, ⟨236, true, (30553/250000)⟩, ⟨36, true, (108047/1000000)⟩, ⟨478, true, (142561/1000000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨568, true, (237719/1000000)⟩, ⟨346, true, (7583/62500)⟩, ⟨468, true, (69367/500000)⟩, ⟨457, true, (100673/1000000)⟩, ⟨247, false, (575559/1000000)⟩, ⟨37, false, (59587/100000)⟩, ⟨59, true, (72069/500000)⟩, ⟨47, true, (130687/1000000)⟩, ⟨25, true, (180061/500000)⟩, ⟨689, true, (72579/500000)⟩, ⟨369, true, (23999/200000)⟩, ⟨356, true, (7269/40000)⟩, ⟨168, true, (24761/200000)⟩, ⟨129, true, (22487/200000)⟩, ⟨358, true, (106699/1000000)⟩, ⟨38, true, (49369/500000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨139, false, (10299540839/15625000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨349, false, (159114809419/200000000000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨235, false, (370631/500000)⟩, ⟨234, false, (302564246219/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨18, false, (749141/1000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (5920412627/12500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 36, 39, 41, 54, 56, 57, 58, 59, 63, 64, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 107, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [67, 3], ⟨58, true, (746481/1000000)⟩⟩, ⟨.polynomial 68, [80, 15], ⟨249, true, (701067/1000000)⟩⟩, ⟨.polynomial 69, [22, 90, 27], ⟨34, true, (2579/8000)⟩⟩, ⟨.polynomial 70, [23, 16, 77], ⟨13, true, (336527/1000000)⟩⟩, ⟨.polynomial 71, [35, 91, 31], ⟨45, true, (8109/25000)⟩⟩, ⟨.polynomial 72, [93, 90, 31], ⟨48, true, (162367/500000)⟩⟩, ⟨.polynomial 73, [93, 12, 73], ⟨56, true, (324421/1000000)⟩⟩, ⟨.polynomial 2, [64, 0, 92], ⟨568, false, (91437/200000)⟩⟩]
def state13 : List Endpoint := [⟨568, false, (91437/200000)⟩, ⟨56, true, (324421/1000000)⟩, ⟨48, true, (162367/500000)⟩, ⟨45, true, (8109/25000)⟩, ⟨13, true, (336527/1000000)⟩, ⟨34, true, (2579/8000)⟩, ⟨249, true, (701067/1000000)⟩, ⟨58, true, (746481/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [21, 93, 44], ⟨18, true, (70457/200000)⟩⟩, ⟨.polynomial 75, [94, 21, 42], ⟨89, true, (385917/1000000)⟩⟩, ⟨.polynomial 76, [29, 91, 45], ⟨235, true, (396937/1000000)⟩⟩, ⟨.polynomial 77, [30, 90, 15], ⟨237, true, (328949/1000000)⟩⟩, ⟨.polynomial 78, [31, 23, 46], ⟨239, true, (37663/100000)⟩⟩, ⟨.polynomial 3, [95, 94, 29], ⟨245, true, (95341/250000)⟩⟩, ⟨.polynomial 79, [96, 93, 29], ⟨247, true, (323447/1000000)⟩⟩, ⟨.polynomial 80, [95, 23, 84], ⟨125, true, (36763/100000)⟩⟩]
def state14 : List Endpoint := [⟨125, true, (36763/100000)⟩, ⟨247, true, (323447/1000000)⟩, ⟨245, true, (95341/250000)⟩, ⟨239, true, (37663/100000)⟩, ⟨237, true, (328949/1000000)⟩, ⟨235, true, (396937/1000000)⟩, ⟨89, true, (385917/1000000)⟩, ⟨18, true, (70457/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 81, [96, 18, 82], ⟨259, true, (79481/250000)⟩⟩, ⟨.polynomial 4, [18, 90, 87], ⟨349, true, (9043/25000)⟩⟩, ⟨.polynomial 82, [89, 88, 41], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 83, [88, 86, 26], ⟨156, true, (78489/250000)⟩⟩, ⟨.polynomial 84, [87, 86, 34], ⟨569, true, (287217/1000000)⟩⟩, ⟨.polynomial 85, [113, 20, 53, 60, 85], ⟨28, true, (30327/250000)⟩⟩, ⟨.polynomial 5, [22, 108, 18, 52, 84], ⟨15, true, (140147/1000000)⟩⟩, ⟨.polynomial 6, [23, 108, 62, 16, 80], ⟨36, true, (112503/1000000)⟩⟩]
def state15 : List Endpoint := [⟨36, true, (112503/1000000)⟩, ⟨15, true, (140147/1000000)⟩, ⟨28, true, (30327/250000)⟩, ⟨569, true, (287217/1000000)⟩, ⟨156, true, (78489/250000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨349, true, (9043/25000)⟩, ⟨259, true, (79481/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 7, [115, 61, 114, 22, 74], ⟨29, true, (111341/1000000)⟩⟩, ⟨.polynomial 9, [107, 8, 23, 106, 76], ⟨269, true, (68671/500000)⟩⟩, ⟨.polynomial 10, [118, 64, 26, 110, 79], ⟨38, true, (51457/500000)⟩⟩, ⟨.polynomial 12, [24, 101, 3, 104, 90], ⟨346, true, (128683/1000000)⟩⟩, ⟨.polynomial 13, [28, 102, 4, 103, 91], ⟨356, true, (92277/500000)⟩⟩, ⟨.polynomial 86, [113, 11, 16, 105, 83], ⟨389, true, (56737/500000)⟩⟩, ⟨.polynomial 87, [105, 40, 68, 104, 48], ⟨138, true, (25281/200000)⟩⟩, ⟨.polynomial 88, [26, 111, 118, 17, 96], ⟨457, true, (13037/125000)⟩⟩]
def state16 : List Endpoint := [⟨457, true, (13037/125000)⟩, ⟨138, true, (25281/200000)⟩, ⟨389, true, (56737/500000)⟩, ⟨356, true, (92277/500000)⟩, ⟨346, true, (128683/1000000)⟩, ⟨38, true, (51457/500000)⟩, ⟨269, true, (68671/500000)⟩, ⟨29, true, (111341/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 16, [32, 99, 119, 3, 90], ⟨357, true, (84457/500000)⟩⟩, ⟨.polynomial 18, [120, 57, 32, 100, 91], ⟨578, true, (1851/10000)⟩⟩, ⟨.polynomial 19, [30, 15, 120, 111, 77], ⟨14, true, (222261/1000000)⟩⟩, ⟨.polynomial 89, [28, 71, 120, 15, 27], ⟨16, true, (151717/1000000)⟩⟩, ⟨.polynomial 21, [9, 108, 35, 112, 96], ⟨358, true, (4573/40000)⟩⟩, ⟨.polynomial 22, [12, 18, 123, 35, 96], ⟨129, true, (59461/500000)⟩⟩, ⟨.polynomial 25, [115, 31, 112, 33, 10, 15, 102], ⟨146, true, (46757/200000)⟩⟩, ⟨.polynomial 26, [116, 126, 110, 39, 40, 16, 100], ⟨137, true, (195899/1000000)⟩⟩]
def state17 : List Endpoint := [⟨137, true, (195899/1000000)⟩, ⟨146, true, (46757/200000)⟩, ⟨129, true, (59461/500000)⟩, ⟨358, true, (4573/40000)⟩, ⟨16, true, (151717/1000000)⟩, ⟨14, true, (222261/1000000)⟩, ⟨578, true, (1851/10000)⟩, ⟨357, true, (84457/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨137, true, (195899/1000000)⟩, ⟨146, true, (46757/200000)⟩, ⟨129, true, (59461/500000)⟩, ⟨358, true, (4573/40000)⟩, ⟨16, true, (151717/1000000)⟩, ⟨14, true, (222261/1000000)⟩, ⟨578, true, (1851/10000)⟩, ⟨357, true, (84457/500000)⟩, ⟨457, true, (13037/125000)⟩, ⟨138, true, (25281/200000)⟩, ⟨389, true, (56737/500000)⟩, ⟨38, true, (51457/500000)⟩, ⟨269, true, (68671/500000)⟩, ⟨36, true, (112503/1000000)⟩, ⟨15, true, (140147/1000000)⟩, ⟨28, true, (30327/250000)⟩, ⟨569, true, (287217/1000000)⟩, ⟨156, true, (78489/250000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨349, true, (9043/25000)⟩, ⟨125, true, (36763/100000)⟩, ⟨247, true, (323447/1000000)⟩, ⟨245, true, (95341/250000)⟩, ⟨237, true, (328949/1000000)⟩, ⟨235, true, (396937/1000000)⟩, ⟨89, true, (385917/1000000)⟩, ⟨18, true, (70457/200000)⟩, ⟨568, false, (91437/200000)⟩, ⟨56, true, (324421/1000000)⟩, ⟨48, true, (162367/500000)⟩, ⟨249, true, (701067/1000000)⟩, ⟨58, true, (746481/1000000)⟩, ⟨35, true, (713587/1000000)⟩, ⟨347, true, (4393/25000)⟩, ⟨367, true, (113737/1000000)⟩, ⟨78, true, (95627/250000)⟩, ⟨67, true, (138421/1000000)⟩, ⟨17, true, (6459/50000)⟩, ⟨368, true, (47727/500000)⟩, ⟨689, false, (464639/1000000)⟩, ⟨236, true, (30553/250000)⟩, ⟨478, true, (142561/1000000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨247, false, (575559/1000000)⟩, ⟨37, false, (59587/100000)⟩, ⟨25, true, (180061/500000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨349, false, (159114809419/200000000000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨235, false, (370631/500000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨18, false, (749141/1000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (5920412627/12500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 38, 39, 40, 41, 44, 45, 46, 49, 50, 57, 59, 61, 62, 63, 68, 69, 72, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 27, [78, 31, 38, 14, 9, 28, 68], ⟨168, true, (17883/125000)⟩⟩, ⟨.polynomial 28, [19, 94, 3, 93, 31, 5, 57], ⟨69, true, (167991/1000000)⟩⟩, ⟨.polynomial 90, [22, 91, 19, 17, 87, 28, 63], ⟨126, true, (120097/1000000)⟩⟩, ⟨.polynomial 91, [84, 92, 4, 14, 81, 32, 63], ⟨346, true, (32851/250000)⟩⟩, ⟨.polynomial 29, [83, 93, 21, 15, 82, 35, 64], ⟨356, true, (194597/1000000)⟩⟩, ⟨.polynomial 32, [33, 14, 94, 84, 36, 83, 72], ⟨568, true, (238279/1000000)⟩⟩, ⟨.polynomial 32, [34, 15, 95, 85, 37, 84, 33], ⟨13, true, (337891/1000000)⟩⟩, ⟨.polynomial 34, [93, 7, 90, 88, 28, 85, 64], ⟨467, true, (142657/1000000)⟩⟩]
def state18 : List Endpoint := [⟨467, true, (142657/1000000)⟩, ⟨13, true, (337891/1000000)⟩, ⟨568, true, (238279/1000000)⟩, ⟨356, true, (194597/1000000)⟩, ⟨346, true, (32851/250000)⟩, ⟨126, true, (120097/1000000)⟩, ⟨69, true, (167991/1000000)⟩, ⟨168, true, (17883/125000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 35, [26, 48, 10, 4, 38, 86, 64], ⟨369, true, (34009/250000)⟩⟩, ⟨.polynomial 36, [55, 84, 93, 14, 100, 96, 58], ⟨27, true, (1219/6250)⟩⟩, ⟨.polynomial 92, [24, 51, 36, 18, 41, 85, 57], ⟨47, true, (154697/1000000)⟩⟩, ⟨.polynomial 93, [37, 85, 36, 86, 101, 52, 53], ⟨189, true, (39669/200000)⟩⟩, ⟨.polynomial 39, [88, 49, 43, 87, 41, 85, 77], ⟨178, true, (2528/15625)⟩⟩, ⟨.polynomial 94, [109, 7, 37, 102, 59, 51, 81], ⟨268, true, (6749/62500)⟩⟩, ⟨.polynomial 95, [17, 12, 45, 5, 25, 30, 82], ⟨689, true, (17369/100000)⟩⟩, ⟨.polynomial 42, [47, 58, 29, 92, 8, 85, 66], ⟨79, true, (18591/125000)⟩⟩]
def state19 : List Endpoint := [⟨79, true, (18591/125000)⟩, ⟨689, true, (17369/100000)⟩, ⟨268, true, (6749/62500)⟩, ⟨178, true, (2528/15625)⟩, ⟨189, true, (39669/200000)⟩, ⟨47, true, (154697/1000000)⟩, ⟨27, true, (1219/6250)⟩, ⟨369, true, (34009/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 43, [6, 107, 100], ⟨25, true, (4763/12500)⟩⟩, ⟨.polynomial 46, [30, 21, 95], ⟨13, true, (17861/50000)⟩⟩, ⟨.polynomial 48, [7, 109, 26], ⟨45, true, (351993/1000000)⟩⟩, ⟨.polynomial 96, [8, 3, 93], ⟨49, true, (15857/40000)⟩⟩, ⟨.polynomial 51, [24, 109, 19], ⟨18, true, (387781/1000000)⟩⟩, ⟨.polynomial 97, [110, 19, 6], ⟨89, true, (434681/1000000)⟩⟩, ⟨.polynomial 53, [62, 19, 100], ⟨123, true, (335309/1000000)⟩⟩, ⟨.polynomial 55, [109, 106, 15], ⟨247, true, (328657/1000000)⟩⟩]
def state20 : List Endpoint := [⟨247, true, (328657/1000000)⟩, ⟨123, true, (335309/1000000)⟩, ⟨89, true, (434681/1000000)⟩, ⟨18, true, (387781/1000000)⟩, ⟨49, true, (15857/40000)⟩, ⟨45, true, (351993/1000000)⟩, ⟨13, true, (17861/50000)⟩, ⟨25, true, (4763/12500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 98, [10, 36, 9], ⟨289, true, (52377/125000)⟩⟩, ⟨.polynomial 58, [32, 102, 95], ⟨359, true, (177457/500000)⟩⟩, ⟨.polynomial 99, [34, 101, 99], ⟨145, true, (36287/125000)⟩⟩, ⟨.polynomial 60, [100, 33, 14], ⟨158, true, (109973/250000)⟩⟩, ⟨.polynomial 62, [10, 73], ⟨17, true, (37287/250000)⟩⟩, ⟨.polynomial 63, [45, 91], ⟨59, true, (148383/1000000)⟩⟩, ⟨.polynomial 100, [46, 69], ⟨589, true, (31353/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [100, 115, 122, 21, 42, 119, 34], ⟨378, true, (50537/500000)⟩⟩]
def state21 : List Endpoint := [⟨378, true, (50537/500000)⟩, ⟨589, true, (31353/200000)⟩, ⟨59, true, (148383/1000000)⟩, ⟨17, true, (37287/250000)⟩, ⟨158, true, (109973/250000)⟩, ⟨145, true, (36287/125000)⟩, ⟨359, true, (177457/500000)⟩, ⟨289, true, (52377/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [101, 116, 123, 22, 13, 54], ⟨457, true, (5419/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [101, 28, 61, 46, 15, 47], ⟨16, true, (152133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [101, 112, 0, 47, 65, 37, 6], ⟨568, true, (4086/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [102, 113, 1, 48, 70, 3, 22], ⟨678, true, (75991/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [103, 114, 2, 49, 20, 113, 79], ⟨679, true, (1646/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [82, 71, 73, 50, 66, 117, 78], ⟨468, true, (146589/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [103, 5, 129, 27, 128, 56, 110], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [101, 110, 75, 130, 71, 34], ⟨357, true, (170803/1000000)⟩⟩]
def state22 : List Endpoint := [⟨357, true, (170803/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨468, true, (146589/1000000)⟩, ⟨679, true, (1646/15625)⟩, ⟨678, true, (75991/500000)⟩, ⟨568, true, (4086/15625)⟩, ⟨16, true, (152133/1000000)⟩, ⟨457, true, (5419/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨357, true, (170803/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨468, true, (146589/1000000)⟩, ⟨679, true, (1646/15625)⟩, ⟨678, true, (75991/500000)⟩, ⟨568, true, (4086/15625)⟩, ⟨457, true, (5419/50000)⟩, ⟨589, true, (31353/200000)⟩, ⟨59, true, (148383/1000000)⟩, ⟨17, true, (37287/250000)⟩, ⟨145, true, (36287/125000)⟩, ⟨359, true, (177457/500000)⟩, ⟨289, true, (52377/125000)⟩, ⟨247, true, (328657/1000000)⟩, ⟨123, true, (335309/1000000)⟩, ⟨89, true, (434681/1000000)⟩, ⟨18, true, (387781/1000000)⟩, ⟨49, true, (15857/40000)⟩, ⟨25, true, (4763/12500)⟩, ⟨189, true, (39669/200000)⟩, ⟨47, true, (154697/1000000)⟩, ⟨369, true, (34009/250000)⟩, ⟨467, true, (142657/1000000)⟩, ⟨356, true, (194597/1000000)⟩, ⟨346, true, (32851/250000)⟩, ⟨126, true, (120097/1000000)⟩, ⟨168, true, (17883/125000)⟩, ⟨146, true, (46757/200000)⟩, ⟨129, true, (59461/500000)⟩, ⟨358, true, (4573/40000)⟩, ⟨138, true, (25281/200000)⟩, ⟨389, true, (56737/500000)⟩, ⟨38, true, (51457/500000)⟩, ⟨15, true, (140147/1000000)⟩, ⟨156, true, (78489/250000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨349, true, (9043/25000)⟩, ⟨245, true, (95341/250000)⟩, ⟨237, true, (328949/1000000)⟩, ⟨56, true, (324421/1000000)⟩, ⟨48, true, (162367/500000)⟩, ⟨249, true, (701067/1000000)⟩, ⟨58, true, (746481/1000000)⟩, ⟨35, true, (713587/1000000)⟩, ⟨347, true, (4393/25000)⟩, ⟨78, true, (95627/250000)⟩, ⟨67, true, (138421/1000000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨247, false, (575559/1000000)⟩, ⟨37, false, (59587/100000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨349, false, (159114809419/200000000000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨235, false, (370631/500000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨18, false, (749141/1000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (5920412627/12500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 23, 28, 29, 31, 32, 35, 36, 37, 39, 41, 42, 43, 49, 50, 51, 54, 57, 58, 59, 62, 63, 68, 69, 70, 71, 72, 73, 75, 76, 82, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [65, 74, 46, 94, 40, 79, 2], ⟨478, true, (146661/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [66, 75, 47, 95, 43, 6], ⟨578, true, (189573/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [66, 7, 94, 41, 45, 34], ⟨36, true, (28513/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [67, 8, 95, 42, 36, 19], ⟨16, true, (158743/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [68, 9, 96, 43, 12, 19], ⟨69, true, (22127/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [69, 10, 97, 44, 76, 34], ⟨356, false, (25623/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [70, 11, 98, 45, 75, 17, 37], ⟨369, false, (348621/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [71, 12, 99, 46, 69, 14], ⟨689, false, (220257/500000)⟩⟩]
def state23 : List Endpoint := [⟨689, false, (220257/500000)⟩, ⟨369, false, (348621/1000000)⟩, ⟨356, false, (25623/62500)⟩, ⟨69, true, (22127/125000)⟩, ⟨16, true, (158743/1000000)⟩, ⟨36, true, (28513/250000)⟩, ⟨578, true, (189573/1000000)⟩, ⟨478, true, (146661/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [72, 6, 53, 102, 72], ⟨78, false, (592033/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 13, 101, 55, 107, 47, 100], ⟨236, true, (8129/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [70, 91, 35, 0, 47, 95, 20], ⟨456, true, (50309/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [71, 92, 36, 1, 52, 47, 46], ⟨469, true, (185851/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [72, 93, 37, 2, 24, 43, 31], ⟨689, true, (34867/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 40, 38, 102, 104, 96, 43], ⟨368, true, (96581/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [62, 36, 100, 103, 42, 49, 15], ⟨169, true, (74623/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [70, 92, 95, 59, 29, 105, 43], ⟨127, true, (190929/1000000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (190929/1000000)⟩, ⟨169, true, (74623/500000)⟩, ⟨368, true, (96581/1000000)⟩, ⟨689, true, (34867/200000)⟩, ⟨469, true, (185851/500000)⟩, ⟨456, true, (50309/250000)⟩, ⟨236, true, (8129/62500)⟩, ⟨78, false, (592033/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [69, 89, 96, 16, 97, 50, 1], ⟨167, true, (133681/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [69, 93, 95, 23, 112, 56, 13], ⟨67, true, (36893/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [70, 94, 96, 24, 58, 60, 34], ⟨78, true, (103117/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [71, 95, 97, 25, 43, 42, 100], ⟨367, true, (58901/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [72, 96, 98, 26, 22, 25, 46], ⟨678, true, (164671/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [72, 4, 95, 97, 106, 105, 45], ⟨347, true, (45581/250000)⟩⟩, ⟨.polynomial 66, [2, 96], ⟨35, true, (179413/250000)⟩⟩, ⟨.polynomial 67, [97, 2], ⟨58, true, (764521/1000000)⟩⟩]
def state25 : List Endpoint := [⟨58, true, (764521/1000000)⟩, ⟨35, true, (179413/250000)⟩, ⟨347, true, (45581/250000)⟩, ⟨678, true, (164671/1000000)⟩, ⟨367, true, (58901/500000)⟩, ⟨78, true, (103117/250000)⟩, ⟨67, true, (36893/250000)⟩, ⟨167, true, (133681/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 68, [110, 27], ⟨249, true, (352597/500000)⟩⟩, ⟨.polynomial 69, [22, 120, 49], ⟨34, true, (42307/125000)⟩⟩, ⟨.polynomial 70, [23, 22, 107], ⟨13, true, (73159/200000)⟩⟩, ⟨.polynomial 71, [47, 121, 33], ⟨45, true, (356077/1000000)⟩⟩, ⟨.polynomial 72, [123, 120, 30], ⟨48, true, (332589/1000000)⟩⟩, ⟨.polynomial 73, [123, 11, 103], ⟨56, true, (83393/250000)⟩⟩, ⟨.polynomial 2, [94, 0, 122], ⟨568, false, (224017/500000)⟩⟩, ⟨.polynomial 74, [27, 123, 57], ⟨18, true, (394807/1000000)⟩⟩]
def state26 : List Endpoint := [⟨18, true, (394807/1000000)⟩, ⟨568, false, (224017/500000)⟩, ⟨56, true, (83393/250000)⟩, ⟨48, true, (332589/1000000)⟩, ⟨45, true, (356077/1000000)⟩, ⟨13, true, (73159/200000)⟩, ⟨34, true, (42307/125000)⟩, ⟨249, true, (352597/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨18, true, (394807/1000000)⟩, ⟨568, false, (224017/500000)⟩, ⟨56, true, (83393/250000)⟩, ⟨48, true, (332589/1000000)⟩, ⟨45, true, (356077/1000000)⟩, ⟨13, true, (73159/200000)⟩, ⟨34, true, (42307/125000)⟩, ⟨249, true, (352597/500000)⟩, ⟨58, true, (764521/1000000)⟩, ⟨35, true, (179413/250000)⟩, ⟨347, true, (45581/250000)⟩, ⟨678, true, (164671/1000000)⟩, ⟨367, true, (58901/500000)⟩, ⟨78, true, (103117/250000)⟩, ⟨67, true, (36893/250000)⟩, ⟨167, true, (133681/1000000)⟩, ⟨127, true, (190929/1000000)⟩, ⟨368, true, (96581/1000000)⟩, ⟨689, true, (34867/200000)⟩, ⟨469, true, (185851/500000)⟩, ⟨456, true, (50309/250000)⟩, ⟨236, true, (8129/62500)⟩, ⟨689, false, (220257/500000)⟩, ⟨369, false, (348621/1000000)⟩, ⟨356, false, (25623/62500)⟩, ⟨69, true, (22127/125000)⟩, ⟨478, true, (146661/1000000)⟩, ⟨357, true, (170803/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨679, true, (1646/15625)⟩, ⟨568, true, (4086/15625)⟩, ⟨59, true, (148383/1000000)⟩, ⟨17, true, (37287/250000)⟩, ⟨247, true, (328657/1000000)⟩, ⟨49, true, (15857/40000)⟩, ⟨25, true, (4763/12500)⟩, ⟨369, true, (34009/250000)⟩, ⟨356, true, (194597/1000000)⟩, ⟨168, true, (17883/125000)⟩, ⟨129, true, (59461/500000)⟩, ⟨358, true, (4573/40000)⟩, ⟨38, true, (51457/500000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨247, false, (575559/1000000)⟩, ⟨37, false, (59587/100000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨349, false, (159114809419/200000000000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨235, false, (370631/500000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨18, false, (749141/1000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (5920412627/12500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 31, 32, 33, 35, 37, 40, 41, 45, 49, 50, 53, 55, 58, 60, 61, 64, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 75, [87, 25, 18], ⟨89, true, (444351/1000000)⟩⟩, ⟨.polynomial 76, [22, 84, 38], ⟨235, true, (417661/1000000)⟩⟩, ⟨.polynomial 77, [23, 83, 14], ⟨237, true, (170433/500000)⟩⟩, ⟨.polynomial 3, [87, 86, 23], ⟨245, true, (96809/250000)⟩⟩, ⟨.polynomial 80, [86, 20, 75], ⟨125, true, (376929/1000000)⟩⟩, ⟨.polynomial 4, [15, 80, 77], ⟨349, true, (92081/250000)⟩⟩, ⟨.polynomial 101, [33, 81, 74], ⟨359, true, (356803/1000000)⟩⟩, ⟨.polynomial 82, [80, 79, 35], ⟨149, true, (38431/125000)⟩⟩]
def state27 : List Endpoint := [⟨149, true, (38431/125000)⟩, ⟨359, true, (356803/1000000)⟩, ⟨349, true, (92081/250000)⟩, ⟨125, true, (376929/1000000)⟩, ⟨245, true, (96809/250000)⟩, ⟨237, true, (170433/500000)⟩, ⟨235, true, (417661/1000000)⟩, ⟨89, true, (444351/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 83, [79, 77, 23], ⟨156, true, (319681/1000000)⟩⟩, ⟨.polynomial 84, [78, 77, 38], ⟨569, true, (18209/62500)⟩⟩, ⟨.polynomial 85, [103, 18, 45, 51, 76], ⟨28, true, (7967/62500)⟩⟩, ⟨.polynomial 6, [20, 98, 52, 13, 70], ⟨36, true, (115561/1000000)⟩⟩, ⟨.polynomial 102, [20, 100, 43, 12, 69], ⟨15, true, (37069/250000)⟩⟩, ⟨.polynomial 7, [105, 52, 104, 20, 67], ⟨29, true, (113871/1000000)⟩⟩, ⟨.polynomial 10, [107, 54, 23, 100, 70], ⟨38, true, (104381/1000000)⟩⟩, ⟨.polynomial 12, [21, 91, 3, 94, 80], ⟨346, true, (13323/100000)⟩⟩]
def state28 : List Endpoint := [⟨346, true, (13323/100000)⟩, ⟨38, true, (104381/1000000)⟩, ⟨29, true, (113871/1000000)⟩, ⟨15, true, (37069/250000)⟩, ⟨36, true, (115561/1000000)⟩, ⟨28, true, (7967/62500)⟩, ⟨569, true, (18209/62500)⟩, ⟨156, true, (319681/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 87, [93, 33, 56, 92, 40], ⟨138, true, (137513/1000000)⟩⟩, ⟨.polynomial 103, [57, 53, 10, 34, 41], ⟨389, true, (121991/1000000)⟩⟩, ⟨.polynomial 88, [22, 100, 107, 14, 85], ⟨457, true, (109851/1000000)⟩⟩, ⟨.polynomial 18, [108, 49, 27, 88, 79], ⟨578, true, (96483/500000)⟩⟩, ⟨.polynomial 104, [8, 10, 22, 56, 44], ⟨69, true, (192809/1000000)⟩⟩, ⟨.polynomial 89, [23, 59, 108, 12, 22], ⟨16, true, (172871/1000000)⟩⟩, ⟨.polynomial 21, [7, 96, 30, 100, 84], ⟨358, true, (116951/1000000)⟩⟩, ⟨.polynomial 22, [9, 15, 111, 30, 84], ⟨129, true, (120769/1000000)⟩⟩]
def state29 : List Endpoint := [⟨129, true, (120769/1000000)⟩, ⟨358, true, (116951/1000000)⟩, ⟨16, true, (172871/1000000)⟩, ⟨69, true, (192809/1000000)⟩, ⟨578, true, (96483/500000)⟩, ⟨457, true, (109851/1000000)⟩, ⟨389, true, (121991/1000000)⟩, ⟨138, true, (137513/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 25, [103, 26, 100, 28, 8, 11, 90], ⟨146, true, (48841/200000)⟩⟩, ⟨.polynomial 26, [104, 114, 98, 34, 35, 12, 88], ⟨137, true, (3124/15625)⟩⟩, ⟨.polynomial 27, [102, 34, 43, 13, 9, 28, 92], ⟨168, true, (151711/1000000)⟩⟩, ⟨.polynomial 90, [22, 114, 18, 16, 110, 27, 86], ⟨126, true, (64327/500000)⟩⟩, ⟨.polynomial 105, [47, 13, 64, 31, 22, 115, 85], ⟨346, true, (135257/1000000)⟩⟩, ⟨.polynomial 29, [106, 116, 20, 14, 105, 37, 87], ⟨356, true, (198249/1000000)⟩⟩, ⟨.polynomial 34, [114, 4, 111, 109, 63, 106, 85], ⟨467, true, (8999/62500)⟩⟩, ⟨.polynomial 106, [23, 19, 119, 2, 65, 107, 54], ⟨14, true, (243747/1000000)⟩⟩]
def state30 : List Endpoint := [⟨14, true, (243747/1000000)⟩, ⟨467, true, (8999/62500)⟩, ⟨356, true, (198249/1000000)⟩, ⟨346, true, (135257/1000000)⟩, ⟨126, true, (64327/500000)⟩, ⟨168, true, (151711/1000000)⟩, ⟨137, true, (3124/15625)⟩, ⟨146, true, (48841/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 35, [24, 53, 8, 3, 39, 108, 86], ⟨369, true, (28111/200000)⟩⟩, ⟨.polynomial 36, [68, 106, 115, 1, 122, 118, 80], ⟨27, true, (25319/125000)⟩⟩, ⟨.polynomial 92, [21, 60, 34, 15, 42, 107, 79], ⟨47, true, (167049/1000000)⟩⟩, ⟨.polynomial 93, [35, 107, 34, 108, 123, 61, 77], ⟨189, true, (222003/1000000)⟩⟩, ⟨.polynomial 39, [110, 68, 44, 109, 39, 107, 99], ⟨178, true, (167973/1000000)⟩⟩, ⟨.polynomial 94, [130, 67, 35, 124, 72, 54, 103], ⟨268, true, (11551/100000)⟩⟩, ⟨.polynomial 95, [15, 17, 46, 5, 23, 28, 104], ⟨689, true, (92683/500000)⟩⟩, ⟨.polynomial 42, [48, 67, 26, 114, 44, 107, 88], ⟨79, true, (155957/1000000)⟩⟩]
def state31 : List Endpoint := [⟨79, true, (155957/1000000)⟩, ⟨689, true, (92683/500000)⟩, ⟨268, true, (11551/100000)⟩, ⟨178, true, (167973/1000000)⟩, ⟨189, true, (222003/1000000)⟩, ⟨47, true, (167049/1000000)⟩, ⟨27, true, (25319/125000)⟩, ⟨369, true, (28111/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨79, true, (155957/1000000)⟩, ⟨689, true, (92683/500000)⟩, ⟨268, true, (11551/100000)⟩, ⟨178, true, (167973/1000000)⟩, ⟨189, true, (222003/1000000)⟩, ⟨47, true, (167049/1000000)⟩, ⟨27, true, (25319/125000)⟩, ⟨369, true, (28111/200000)⟩, ⟨467, true, (8999/62500)⟩, ⟨356, true, (198249/1000000)⟩, ⟨346, true, (135257/1000000)⟩, ⟨126, true, (64327/500000)⟩, ⟨168, true, (151711/1000000)⟩, ⟨146, true, (48841/200000)⟩, ⟨129, true, (120769/1000000)⟩, ⟨358, true, (116951/1000000)⟩, ⟨16, true, (172871/1000000)⟩, ⟨69, true, (192809/1000000)⟩, ⟨578, true, (96483/500000)⟩, ⟨457, true, (109851/1000000)⟩, ⟨389, true, (121991/1000000)⟩, ⟨138, true, (137513/1000000)⟩, ⟨38, true, (104381/1000000)⟩, ⟨15, true, (37069/250000)⟩, ⟨36, true, (115561/1000000)⟩, ⟨569, true, (18209/62500)⟩, ⟨156, true, (319681/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨349, true, (92081/250000)⟩, ⟨245, true, (96809/250000)⟩, ⟨237, true, (170433/500000)⟩, ⟨56, true, (83393/250000)⟩, ⟨48, true, (332589/1000000)⟩, ⟨249, true, (352597/500000)⟩, ⟨58, true, (764521/1000000)⟩, ⟨35, true, (179413/250000)⟩, ⟨347, true, (45581/250000)⟩, ⟨678, true, (164671/1000000)⟩, ⟨367, true, (58901/500000)⟩, ⟨78, true, (103117/250000)⟩, ⟨67, true, (36893/250000)⟩, ⟨236, true, (8129/62500)⟩, ⟨689, false, (220257/500000)⟩, ⟨478, true, (146661/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨247, false, (575559/1000000)⟩, ⟨37, false, (59587/100000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨349, false, (159114809419/200000000000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨235, false, (370631/500000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (5920412627/12500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 30, 31, 32, 34, 36, 37, 42, 43, 47, 48, 49, 50, 51, 52, 53, 54, 61, 62, 66, 68, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 43, [6, 91, 84], ⟨25, true, (48569/125000)⟩⟩, ⟨.polynomial 44, [25, 93, 11], ⟨34, true, (171909/500000)⟩⟩, ⟨.polynomial 46, [26, 18, 80], ⟨13, true, (47679/125000)⟩⟩, ⟨.polynomial 48, [8, 94, 22], ⟨45, true, (3699/10000)⟩⟩, ⟨.polynomial 51, [20, 93, 16], ⟨18, true, (208791/500000)⟩⟩, ⟨.polynomial 97, [94, 22, 6], ⟨89, true, (18847/40000)⟩⟩, ⟨.polynomial 53, [47, 17, 84], ⟨123, true, (175859/500000)⟩⟩, ⟨.polynomial 55, [93, 90, 15], ⟨247, true, (5156/15625)⟩⟩]
def state32 : List Endpoint := [⟨247, true, (5156/15625)⟩, ⟨123, true, (175859/500000)⟩, ⟨89, true, (18847/40000)⟩, ⟨18, true, (208791/500000)⟩, ⟨45, true, (3699/10000)⟩, ⟨13, true, (47679/125000)⟩, ⟨34, true, (171909/500000)⟩, ⟨25, true, (48569/125000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 99, [27, 83, 81], ⟨145, true, (295851/1000000)⟩⟩, ⟨.polynomial 60, [82, 27, 12], ⟨158, true, (453939/1000000)⟩⟩, ⟨.polynomial 62, [7, 57], ⟨17, true, (79629/500000)⟩⟩, ⟨.polynomial 63, [36, 73], ⟨59, true, (30103/200000)⟩⟩, ⟨.polynomial 100, [37, 54], ⟨589, true, (2592/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [82, 97, 104, 19, 9, 42], ⟨457, true, (55947/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [81, 92, 30, 38, 48, 29, 4], ⟨568, true, (33739/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [82, 93, 31, 39, 15, 92, 59], ⟨679, true, (53551/500000)⟩⟩]
def state33 : List Endpoint := [⟨679, true, (53551/500000)⟩, ⟨568, true, (33739/125000)⟩, ⟨457, true, (55947/500000)⟩, ⟨589, true, (2592/15625)⟩, ⟨59, true, (30103/200000)⟩, ⟨17, true, (79629/500000)⟩, ⟨158, true, (453939/1000000)⟩, ⟨145, true, (295851/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [83, 94, 32, 40, 10, 36, 20], ⟨689, true, (47477/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [64, 55, 57, 41, 49, 97, 60], ⟨468, true, (37693/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [83, 4, 109, 23, 108, 45, 90], ⟨179, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [81, 90, 59, 110, 54, 28], ⟨357, true, (86127/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [82, 91, 60, 111, 17, 72, 98], ⟨137, false, (450661/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [83, 92, 61, 112, 53, 97, 3], ⟨478, true, (5957/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [84, 93, 62, 113, 56, 7], ⟨578, true, (194547/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [84, 8, 112, 54, 58, 45], ⟨36, true, (116121/1000000)⟩⟩]
def state34 : List Endpoint := [⟨36, true, (116121/1000000)⟩, ⟨578, true, (194547/1000000)⟩, ⟨478, true, (5957/40000)⟩, ⟨137, false, (450661/1000000)⟩, ⟨357, true, (86127/500000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨468, true, (37693/250000)⟩, ⟨689, true, (47477/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [85, 9, 113, 55, 47, 19], ⟨16, true, (175031/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [86, 10, 114, 56, 13, 19], ⟨69, true, (195709/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [87, 11, 115, 57, 94, 41], ⟨356, false, (79743/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [88, 12, 116, 58, 87, 14], ⟨689, false, (430393/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [89, 5, 67, 119, 89], ⟨78, false, (587059/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 66, 118, 69, 124, 59, 117], ⟨236, true, (66133/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [88, 108, 41, 0, 59, 112, 21], ⟨456, true, (10187/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [89, 109, 42, 1, 23, 67, 106], ⟨467, true, (36181/250000)⟩⟩]
def state35 : List Endpoint := [⟨467, true, (36181/250000)⟩, ⟨456, true, (10187/50000)⟩, ⟨236, true, (66133/500000)⟩, ⟨78, false, (587059/1000000)⟩, ⟨689, false, (430393/1000000)⟩, ⟨356, false, (79743/200000)⟩, ⟨69, true, (195709/1000000)⟩, ⟨16, true, (175031/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [90, 110, 43, 2, 65, 60, 59], ⟨469, true, (37659/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [90, 46, 44, 119, 121, 113, 54], ⟨368, true, (97773/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [80, 2, 117, 120, 48, 61, 15], ⟨169, true, (37779/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [89, 47, 37, 46, 27, 110, 13], ⟨467, true, (145247/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [89, 110, 113, 72, 29, 123, 50], ⟨127, true, (97131/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [88, 107, 114, 17, 115, 63, 2], ⟨167, true, (4217/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [88, 111, 113, 24, 36, 73, 35], ⟨37, true, (83613/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [89, 112, 114, 25, 131, 70, 14], ⟨67, true, (30621/200000)⟩⟩]
def state36 : List Endpoint := [⟨67, true, (30621/200000)⟩, ⟨37, true, (83613/200000)⟩, ⟨167, true, (4217/31250)⟩, ⟨127, true, (97131/500000)⟩, ⟨467, true, (145247/1000000)⟩, ⟨169, true, (37779/250000)⟩, ⟨368, true, (97773/1000000)⟩, ⟨469, true, (37659/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨67, true, (30621/200000)⟩, ⟨37, true, (83613/200000)⟩, ⟨167, true, (4217/31250)⟩, ⟨127, true, (97131/500000)⟩, ⟨467, true, (145247/1000000)⟩, ⟨368, true, (97773/1000000)⟩, ⟨469, true, (37659/100000)⟩, ⟨456, true, (10187/50000)⟩, ⟨236, true, (66133/500000)⟩, ⟨78, false, (587059/1000000)⟩, ⟨689, false, (430393/1000000)⟩, ⟨356, false, (79743/200000)⟩, ⟨69, true, (195709/1000000)⟩, ⟨16, true, (175031/1000000)⟩, ⟨36, true, (116121/1000000)⟩, ⟨478, true, (5957/40000)⟩, ⟨137, false, (450661/1000000)⟩, ⟨357, true, (86127/500000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨468, true, (37693/250000)⟩, ⟨689, true, (47477/250000)⟩, ⟨679, true, (53551/500000)⟩, ⟨568, true, (33739/125000)⟩, ⟨457, true, (55947/500000)⟩, ⟨59, true, (30103/200000)⟩, ⟨17, true, (79629/500000)⟩, ⟨18, true, (208791/500000)⟩, ⟨25, true, (48569/125000)⟩, ⟨268, true, (11551/100000)⟩, ⟨47, true, (167049/1000000)⟩, ⟨369, true, (28111/200000)⟩, ⟨356, true, (198249/1000000)⟩, ⟨346, true, (135257/1000000)⟩, ⟨168, true, (151711/1000000)⟩, ⟨129, true, (120769/1000000)⟩, ⟨358, true, (116951/1000000)⟩, ⟨38, true, (104381/1000000)⟩, ⟨48, true, (332589/1000000)⟩, ⟨58, true, (764521/1000000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨247, false, (575559/1000000)⟩, ⟨37, false, (59587/100000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨235, false, (370631/500000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (5920412627/12500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 35, 39, 42, 45, 47, 49, 50, 52, 54, 55, 62, 72, 74, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [44, 66, 68, 23, 37, 38, 26], ⟨78, true, (106807/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [45, 67, 69, 24, 33, 32, 72], ⟨367, true, (29783/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [46, 68, 70, 25, 21, 24, 35], ⟨678, true, (172079/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [46, 5, 67, 69, 78, 77, 35], ⟨347, true, (7379/40000)⟩⟩, ⟨.polynomial 66, [2, 68], ⟨35, true, (359491/500000)⟩⟩, ⟨.polynomial 67, [69, 2], ⟨58, true, (771929/1000000)⟩⟩, ⟨.polynomial 68, [82, 27], ⟨249, true, (88369/125000)⟩⟩, ⟨.polynomial 70, [21, 20, 78], ⟨13, true, (48019/125000)⟩⟩]
def state37 : List Endpoint := [⟨13, true, (48019/125000)⟩, ⟨249, true, (88369/125000)⟩, ⟨58, true, (771929/1000000)⟩, ⟨35, true, (359491/500000)⟩, ⟨347, true, (7379/40000)⟩, ⟨678, true, (172079/1000000)⟩, ⟨367, true, (29783/250000)⟩, ⟨78, true, (106807/250000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 71, [37, 92, 31], ⟨45, true, (371943/1000000)⟩⟩, ⟨.polynomial 72, [94, 91, 28], ⟨48, true, (84193/250000)⟩⟩, ⟨.polynomial 73, [94, 10, 74], ⟨56, true, (67821/200000)⟩⟩, ⟨.polynomial 2, [65, 0, 93], ⟨568, false, (442501/1000000)⟩⟩, ⟨.polynomial 107, [66, 96, 11], ⟨578, false, (177189/500000)⟩⟩, ⟨.polynomial 74, [26, 95, 46], ⟨18, true, (209871/500000)⟩⟩, ⟨.polynomial 75, [96, 26, 34], ⟨89, true, (478617/1000000)⟩⟩, ⟨.polynomial 76, [23, 93, 46], ⟨235, true, (84703/200000)⟩⟩]
def state38 : List Endpoint := [⟨235, true, (84703/200000)⟩, ⟨89, true, (478617/1000000)⟩, ⟨18, true, (209871/500000)⟩, ⟨578, false, (177189/500000)⟩, ⟨568, false, (442501/1000000)⟩, ⟨56, true, (67821/200000)⟩, ⟨48, true, (84193/250000)⟩, ⟨45, true, (371943/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 77, [24, 92, 14], ⟨237, true, (172199/500000)⟩⟩, ⟨.polynomial 3, [96, 95, 24], ⟨245, true, (19487/50000)⟩⟩, ⟨.polynomial 79, [97, 94, 22], ⟨247, true, (331247/1000000)⟩⟩, ⟨.polynomial 108, [68, 0, 86], ⟨279, false, (451611/1000000)⟩⟩, ⟨.polynomial 80, [97, 23, 86], ⟨125, true, (190131/500000)⟩⟩, ⟨.polynomial 109, [97, 49, 18], ⟨278, true, (380589/1000000)⟩⟩, ⟨.polynomial 4, [18, 92, 89], ⟨349, true, (14819/40000)⟩⟩, ⟨.polynomial 101, [40, 93, 86], ⟨359, true, (179127/500000)⟩⟩]
def state39 : List Endpoint := [⟨359, true, (179127/500000)⟩, ⟨349, true, (14819/40000)⟩, ⟨278, true, (380589/1000000)⟩, ⟨125, true, (190131/500000)⟩, ⟨279, false, (451611/1000000)⟩, ⟨247, true, (331247/1000000)⟩, ⟨245, true, (19487/50000)⟩, ⟨237, true, (172199/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 82, [92, 91, 42], ⟨149, true, (307903/1000000)⟩⟩, ⟨.polynomial 83, [91, 89, 27], ⟨156, true, (20059/62500)⟩⟩, ⟨.polynomial 84, [90, 89, 47], ⟨569, true, (146551/500000)⟩⟩, ⟨.polynomial 85, [115, 21, 54, 63, 88], ⟨28, true, (6491/50000)⟩⟩, ⟨.polynomial 6, [23, 110, 64, 17, 82], ⟨36, true, (58461/500000)⟩⟩, ⟨.polynomial 102, [23, 112, 53, 15, 82], ⟨15, true, (154317/1000000)⟩⟩, ⟨.polynomial 7, [117, 64, 116, 23, 80], ⟨29, true, (114653/1000000)⟩⟩, ⟨.polynomial 10, [119, 66, 26, 112, 83], ⟨38, true, (104877/1000000)⟩⟩]
def state40 : List Endpoint := [⟨38, true, (104877/1000000)⟩, ⟨29, true, (114653/1000000)⟩, ⟨15, true, (154317/1000000)⟩, ⟨36, true, (58461/500000)⟩, ⟨28, true, (6491/50000)⟩, ⟨569, true, (146551/500000)⟩, ⟨156, true, (20059/62500)⟩, ⟨149, true, (307903/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 87, [104, 37, 67, 103, 43], ⟨138, true, (143423/1000000)⟩⟩, ⟨.polynomial 103, [68, 63, 9, 38, 44], ⟨389, true, (64539/500000)⟩⟩, ⟨.polynomial 88, [25, 111, 118, 16, 96], ⟨457, true, (56283/500000)⟩⟩, ⟨.polynomial 16, [30, 99, 119, 66, 90], ⟨357, true, (34501/200000)⟩⟩, ⟨.polynomial 18, [120, 58, 30, 100, 91], ⟨578, true, (9797/50000)⟩⟩, ⟨.polynomial 89, [26, 70, 119, 11, 25], ⟨16, true, (91857/500000)⟩⟩, ⟨.polynomial 110, [27, 58, 120, 11, 26], ⟨69, true, (103567/500000)⟩⟩, ⟨.polynomial 111, [123, 17, 38, 116, 26], ⟨27, true, (52999/250000)⟩⟩]
def state41 : List Endpoint := [⟨27, true, (52999/250000)⟩, ⟨69, true, (103567/500000)⟩, ⟨16, true, (91857/500000)⟩, ⟨578, true, (9797/50000)⟩, ⟨357, true, (34501/200000)⟩, ⟨457, true, (56283/500000)⟩, ⟨389, true, (64539/500000)⟩, ⟨138, true, (143423/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 112, [124, 37, 39, 104, 27], ⟨67, true, (157277/1000000)⟩⟩, ⟨.polynomial 21, [9, 110, 35, 114, 98], ⟨358, true, (59007/500000)⟩⟩, ⟨.polynomial 22, [11, 17, 125, 35, 98], ⟨129, true, (30329/250000)⟩⟩, ⟨.polynomial 24, [123, 127, 111, 70, 24, 13, 101], ⟨127, true, (196341/1000000)⟩⟩, ⟨.polynomial 25, [118, 33, 115, 35, 76, 14, 105], ⟨146, true, (250239/1000000)⟩⟩, ⟨.polynomial 27, [116, 39, 50, 15, 12, 34, 106], ⟨168, true, (156589/1000000)⟩⟩, ⟨.polynomial 113, [51, 70, 12, 35, 76, 40, 107], ⟨689, true, (192957/1000000)⟩⟩, ⟨.polynomial 90, [26, 129, 21, 19, 125, 33, 101], ⟨126, true, (26541/200000)⟩⟩]
def state42 : List Endpoint := [⟨126, true, (26541/200000)⟩, ⟨689, true, (192957/1000000)⟩, ⟨168, true, (156589/1000000)⟩, ⟨146, true, (250239/1000000)⟩, ⟨127, true, (196341/1000000)⟩, ⟨129, true, (30329/250000)⟩, ⟨358, true, (59007/500000)⟩, ⟨67, true, (157277/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨126, true, (26541/200000)⟩, ⟨689, true, (192957/1000000)⟩, ⟨168, true, (156589/1000000)⟩, ⟨146, true, (250239/1000000)⟩, ⟨127, true, (196341/1000000)⟩, ⟨129, true, (30329/250000)⟩, ⟨358, true, (59007/500000)⟩, ⟨67, true, (157277/1000000)⟩, ⟨27, true, (52999/250000)⟩, ⟨69, true, (103567/500000)⟩, ⟨16, true, (91857/500000)⟩, ⟨578, true, (9797/50000)⟩, ⟨357, true, (34501/200000)⟩, ⟨457, true, (56283/500000)⟩, ⟨389, true, (64539/500000)⟩, ⟨138, true, (143423/1000000)⟩, ⟨38, true, (104877/1000000)⟩, ⟨29, true, (114653/1000000)⟩, ⟨15, true, (154317/1000000)⟩, ⟨36, true, (58461/500000)⟩, ⟨569, true, (146551/500000)⟩, ⟨156, true, (20059/62500)⟩, ⟨149, true, (307903/1000000)⟩, ⟨349, true, (14819/40000)⟩, ⟨279, false, (451611/1000000)⟩, ⟨247, true, (331247/1000000)⟩, ⟨245, true, (19487/50000)⟩, ⟨237, true, (172199/500000)⟩, ⟨235, true, (84703/200000)⟩, ⟨89, true, (478617/1000000)⟩, ⟨18, true, (209871/500000)⟩, ⟨48, true, (84193/250000)⟩, ⟨13, true, (48019/125000)⟩, ⟨249, true, (88369/125000)⟩, ⟨58, true, (771929/1000000)⟩, ⟨35, true, (359491/500000)⟩, ⟨347, true, (7379/40000)⟩, ⟨678, true, (172079/1000000)⟩, ⟨367, true, (29783/250000)⟩, ⟨78, true, (106807/250000)⟩, ⟨37, true, (83613/200000)⟩, ⟨368, true, (97773/1000000)⟩, ⟨469, true, (37659/100000)⟩, ⟨236, true, (66133/500000)⟩, ⟨78, false, (587059/1000000)⟩, ⟨689, false, (430393/1000000)⟩, ⟨478, true, (5957/40000)⟩, ⟨137, false, (450661/1000000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨568, true, (33739/125000)⟩, ⟨17, true, (79629/500000)⟩, ⟨25, true, (48569/125000)⟩, ⟨369, true, (28111/200000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨247, false, (575559/1000000)⟩, ⟨37, false, (59587/100000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨235, false, (370631/500000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (5920412627/12500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 28, 29, 30, 31, 32, 33, 34, 38, 40, 41, 42, 43, 44, 45, 46, 47, 49, 53, 54, 56, 57, 58, 63, 64, 66, 70, 73, 75, 78, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 136] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 105, [42, 16, 52, 31, 23, 96, 67], ⟨346, true, (69337/500000)⟩⟩, ⟨.polynomial 114, [79, 17, 39, 35, 13, 97, 45], ⟨356, true, (200589/1000000)⟩⟩, ⟨.polynomial 35, [24, 45, 7, 1, 35, 87, 66], ⟨369, true, (35539/250000)⟩⟩, ⟨.polynomial 115, [21, 87, 82, 43, 100, 15, 50], ⟨59, true, (153717/1000000)⟩⟩, ⟨.polynomial 116, [104, 85, 101, 29, 21, 86, 57], ⟨129, true, (60679/500000)⟩⟩, ⟨.polynomial 92, [23, 51, 35, 18, 39, 87, 61], ⟨47, true, (87083/500000)⟩⟩, ⟨.polynomial 93, [36, 87, 35, 88, 103, 52, 59], ⟨189, true, (47169/200000)⟩⟩, ⟨.polynomial 39, [90, 57, 41, 89, 38, 87, 79], ⟨178, true, (85449/500000)⟩⟩]
def state43 : List Endpoint := [⟨178, true, (85449/500000)⟩, ⟨189, true, (47169/200000)⟩, ⟨47, true, (87083/500000)⟩, ⟨129, true, (60679/500000)⟩, ⟨59, true, (153717/1000000)⟩, ⟨369, true, (35539/250000)⟩, ⟨356, true, (200589/1000000)⟩, ⟨346, true, (69337/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 94, [109, 57, 36, 104, 59, 49, 83], ⟨268, true, (118417/1000000)⟩⟩, ⟨.polynomial 42, [44, 57, 27, 93, 41, 86, 69], ⟨79, true, (159143/1000000)⟩⟩, ⟨.polynomial 43, [18, 108, 101], ⟨25, true, (99499/250000)⟩⟩, ⟨.polynomial 44, [30, 110, 10], ⟨34, true, (87149/250000)⟩⟩, ⟨.polynomial 46, [31, 22, 97], ⟨13, true, (98409/250000)⟩⟩, ⟨.polynomial 48, [7, 111, 26], ⟨45, true, (94933/250000)⟩⟩, ⟨.polynomial 96, [8, 4, 95], ⟨49, true, (426309/1000000)⟩⟩, ⟨.polynomial 50, [113, 22, 93], ⟨56, true, (343277/1000000)⟩⟩]
def state44 : List Endpoint := [⟨56, true, (343277/1000000)⟩, ⟨49, true, (426309/1000000)⟩, ⟨45, true, (94933/250000)⟩, ⟨13, true, (98409/250000)⟩, ⟨34, true, (87149/250000)⟩, ⟨25, true, (99499/250000)⟩, ⟨79, true, (159143/1000000)⟩, ⟨268, true, (118417/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 51, [26, 112, 18], ⟨18, true, (433303/1000000)⟩⟩, ⟨.polynomial 97, [113, 26, 18], ⟨89, true, (493091/1000000)⟩⟩, ⟨.polynomial 56, [109, 22, 98], ⟨125, true, (382341/1000000)⟩⟩, ⟨.polynomial 58, [31, 103, 96], ⟨359, true, (71701/200000)⟩⟩, ⟨.polynomial 99, [33, 102, 100], ⟨145, true, (149283/500000)⟩⟩, ⟨.polynomial 60, [101, 32, 13], ⟨158, true, (229919/500000)⟩⟩, ⟨.polynomial 117, [30, 46], ⟨29, true, (14801/125000)⟩⟩, ⟨.polynomial 62, [10, 78], ⟨17, true, (164353/1000000)⟩⟩]
def state45 : List Endpoint := [⟨17, true, (164353/1000000)⟩, ⟨29, true, (14801/125000)⟩, ⟨158, true, (229919/500000)⟩, ⟨145, true, (149283/500000)⟩, ⟨359, true, (71701/200000)⟩, ⟨125, true, (382341/1000000)⟩, ⟨89, true, (493091/1000000)⟩, ⟨18, true, (433303/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 100, [44, 69], ⟨589, true, (169789/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [101, 116, 123, 33, 11, 51], ⟨457, true, (113717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [100, 111, 36, 45, 60, 32, 4], ⟨568, true, (54693/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [101, 112, 37, 46, 17, 111, 75], ⟨679, true, (1077/10000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [102, 113, 38, 47, 10, 42, 21], ⟨689, true, (4011/20000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [84, 67, 36, 48, 60, 116, 75], ⟨468, true, (15271/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [102, 4, 128, 24, 127, 52, 109], ⟨179, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [100, 109, 38, 129, 66, 29], ⟨357, true, (34589/200000)⟩⟩]
def state46 : List Endpoint := [⟨357, true, (34589/200000)⟩, ⟨179, true, (24393/200000)⟩, ⟨468, true, (15271/100000)⟩, ⟨689, true, (4011/20000)⟩, ⟨679, true, (1077/10000)⟩, ⟨568, true, (54693/200000)⟩, ⟨457, true, (113717/1000000)⟩, ⟨589, true, (169789/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨357, true, (34589/200000)⟩, ⟨179, true, (24393/200000)⟩, ⟨468, true, (15271/100000)⟩, ⟨689, true, (4011/20000)⟩, ⟨679, true, (1077/10000)⟩, ⟨568, true, (54693/200000)⟩, ⟨457, true, (113717/1000000)⟩, ⟨589, true, (169789/1000000)⟩, ⟨17, true, (164353/1000000)⟩, ⟨29, true, (14801/125000)⟩, ⟨145, true, (149283/500000)⟩, ⟨359, true, (71701/200000)⟩, ⟨125, true, (382341/1000000)⟩, ⟨89, true, (493091/1000000)⟩, ⟨18, true, (433303/1000000)⟩, ⟨56, true, (343277/1000000)⟩, ⟨49, true, (426309/1000000)⟩, ⟨13, true, (98409/250000)⟩, ⟨34, true, (87149/250000)⟩, ⟨25, true, (99499/250000)⟩, ⟨268, true, (118417/1000000)⟩, ⟨47, true, (87083/500000)⟩, ⟨129, true, (60679/500000)⟩, ⟨59, true, (153717/1000000)⟩, ⟨369, true, (35539/250000)⟩, ⟨356, true, (200589/1000000)⟩, ⟨346, true, (69337/500000)⟩, ⟨126, true, (26541/200000)⟩, ⟨168, true, (156589/1000000)⟩, ⟨146, true, (250239/1000000)⟩, ⟨358, true, (59007/500000)⟩, ⟨67, true, (157277/1000000)⟩, ⟨389, true, (64539/500000)⟩, ⟨138, true, (143423/1000000)⟩, ⟨38, true, (104877/1000000)⟩, ⟨15, true, (154317/1000000)⟩, ⟨156, true, (20059/62500)⟩, ⟨149, true, (307903/1000000)⟩, ⟨349, true, (14819/40000)⟩, ⟨247, true, (331247/1000000)⟩, ⟨245, true, (19487/50000)⟩, ⟨237, true, (172199/500000)⟩, ⟨48, true, (84193/250000)⟩, ⟨249, true, (88369/125000)⟩, ⟨58, true, (771929/1000000)⟩, ⟨35, true, (359491/500000)⟩, ⟨347, true, (7379/40000)⟩, ⟨678, true, (172079/1000000)⟩, ⟨78, true, (106807/250000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨247, false, (575559/1000000)⟩, ⟨37, false, (59587/100000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨235, false, (370631/500000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (5920412627/12500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 26, 27, 28, 29, 30, 31, 32, 34, 35, 38, 39, 46, 47, 48, 50, 53, 54, 55, 57, 58, 59, 63, 65, 66, 67, 68, 69, 71, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [65, 74, 31, 94, 17, 56, 81], ⟨137, false, (224183/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [66, 75, 32, 95, 43, 80, 3], ⟨478, true, (37519/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [67, 76, 33, 96, 46, 7], ⟨578, true, (3072/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [67, 8, 95, 18, 48, 37], ⟨36, true, (23523/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [68, 9, 96, 19, 39, 18], ⟨16, true, (186477/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [69, 10, 97, 20, 28, 18], ⟨69, true, (5247/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [70, 11, 98, 21, 77, 36], ⟨356, false, (193699/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [71, 12, 99, 22, 76, 18, 39], ⟨369, false, (321997/1000000)⟩⟩]
def state47 : List Endpoint := [⟨369, false, (321997/1000000)⟩, ⟨356, false, (193699/500000)⟩, ⟨69, true, (5247/25000)⟩, ⟨16, true, (186477/1000000)⟩, ⟨36, true, (23523/200000)⟩, ⟨578, true, (3072/15625)⟩, ⟨478, true, (37519/250000)⟩, ⟨137, false, (224183/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [72, 13, 100, 23, 71, 15], ⟨689, false, (420273/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [73, 6, 57, 103, 73], ⟨78, false, (292499/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 57, 102, 41, 107, 51, 101], ⟨236, true, (26593/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [72, 92, 38, 0, 51, 96, 21], ⟨456, true, (20483/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [73, 93, 39, 1, 51, 58, 90], ⟨467, true, (9119/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [74, 94, 40, 2, 56, 51, 50], ⟨469, true, (377959/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 43, 41, 103, 105, 97, 47], ⟨368, true, (49203/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [65, 2, 101, 104, 37, 52, 16], ⟨169, true, (75799/500000)⟩⟩]
def state48 : List Endpoint := [⟨169, true, (75799/500000)⟩, ⟨368, true, (49203/500000)⟩, ⟨469, true, (377959/1000000)⟩, ⟨467, true, (9119/62500)⟩, ⟨456, true, (20483/100000)⟩, ⟨236, true, (26593/200000)⟩, ⟨78, false, (292499/500000)⟩, ⟨689, false, (420273/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [73, 44, 36, 43, 55, 94, 14], ⟨467, true, (29469/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [72, 90, 97, 17, 98, 53, 1], ⟨167, true, (135269/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [72, 94, 96, 24, 36, 63, 35], ⟨37, true, (423971/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [73, 95, 97, 25, 114, 34, 14], ⟨67, true, (157589/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [74, 96, 98, 26, 62, 64, 34], ⟨78, true, (54347/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [75, 97, 99, 27, 47, 46, 102], ⟨367, true, (15019/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [76, 98, 100, 28, 24, 27, 50], ⟨678, true, (174943/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [76, 5, 97, 99, 108, 107, 49], ⟨347, true, (7399/40000)⟩⟩]
def state49 : List Endpoint := [⟨347, true, (7399/40000)⟩, ⟨678, true, (174943/1000000)⟩, ⟨367, true, (15019/125000)⟩, ⟨78, true, (54347/125000)⟩, ⟨67, true, (157589/1000000)⟩, ⟨37, true, (423971/1000000)⟩, ⟨167, true, (135269/1000000)⟩, ⟨467, true, (29469/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨347, true, (7399/40000)⟩, ⟨678, true, (174943/1000000)⟩, ⟨367, true, (15019/125000)⟩, ⟨78, true, (54347/125000)⟩, ⟨67, true, (157589/1000000)⟩, ⟨37, true, (423971/1000000)⟩, ⟨167, true, (135269/1000000)⟩, ⟨467, true, (29469/200000)⟩, ⟨368, true, (49203/500000)⟩, ⟨469, true, (377959/1000000)⟩, ⟨456, true, (20483/100000)⟩, ⟨236, true, (26593/200000)⟩, ⟨78, false, (292499/500000)⟩, ⟨689, false, (420273/1000000)⟩, ⟨369, false, (321997/1000000)⟩, ⟨356, false, (193699/500000)⟩, ⟨69, true, (5247/25000)⟩, ⟨16, true, (186477/1000000)⟩, ⟨36, true, (23523/200000)⟩, ⟨478, true, (37519/250000)⟩, ⟨137, false, (224183/500000)⟩, ⟨357, true, (34589/200000)⟩, ⟨179, true, (24393/200000)⟩, ⟨468, true, (15271/100000)⟩, ⟨689, true, (4011/20000)⟩, ⟨679, true, (1077/10000)⟩, ⟨568, true, (54693/200000)⟩, ⟨457, true, (113717/1000000)⟩, ⟨17, true, (164353/1000000)⟩, ⟨29, true, (14801/125000)⟩, ⟨125, true, (382341/1000000)⟩, ⟨49, true, (426309/1000000)⟩, ⟨25, true, (99499/250000)⟩, ⟨268, true, (118417/1000000)⟩, ⟨47, true, (87083/500000)⟩, ⟨59, true, (153717/1000000)⟩, ⟨369, true, (35539/250000)⟩, ⟨356, true, (200589/1000000)⟩, ⟨168, true, (156589/1000000)⟩, ⟨358, true, (59007/500000)⟩, ⟨38, true, (104877/1000000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨37, false, (59587/100000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨235, false, (370631/500000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (5920412627/12500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 36, 40, 43, 44, 45, 47, 48, 49, 52, 54, 58, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 66, [2, 65], ⟨35, true, (360001/500000)⟩⟩, ⟨.polynomial 67, [66, 2], ⟨58, true, (774793/1000000)⟩⟩, ⟨.polynomial 68, [79, 27], ⟨249, true, (14151/20000)⟩⟩, ⟨.polynomial 70, [21, 20, 75], ⟨13, true, (99273/250000)⟩⟩, ⟨.polynomial 71, [38, 89, 31], ⟨45, true, (380883/1000000)⟩⟩, ⟨.polynomial 72, [91, 88, 28], ⟨48, true, (33871/100000)⟩⟩, ⟨.polynomial 73, [91, 10, 71], ⟨56, true, (343589/1000000)⟩⟩, ⟨.polynomial 2, [62, 0, 90], ⟨568, false, (438017/1000000)⟩⟩]
def state50 : List Endpoint := [⟨568, false, (438017/1000000)⟩, ⟨56, true, (343589/1000000)⟩, ⟨48, true, (33871/100000)⟩, ⟨45, true, (380883/1000000)⟩, ⟨13, true, (99273/250000)⟩, ⟨249, true, (14151/20000)⟩, ⟨58, true, (774793/1000000)⟩, ⟨35, true, (360001/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 107, [63, 93, 11], ⟨578, false, (34683/100000)⟩⟩, ⟨.polynomial 74, [26, 92, 47], ⟨18, true, (218033/500000)⟩⟩, ⟨.polynomial 75, [93, 26, 34], ⟨89, true, (50343/100000)⟩⟩, ⟨.polynomial 76, [22, 90, 48], ⟨235, true, (213277/500000)⟩⟩, ⟨.polynomial 77, [23, 89, 14], ⟨237, true, (346117/1000000)⟩⟩, ⟨.polynomial 3, [93, 92, 23], ⟨245, true, (39083/100000)⟩⟩, ⟨.polynomial 79, [94, 91, 21], ⟨247, true, (66669/200000)⟩⟩, ⟨.polynomial 108, [65, 0, 83], ⟨279, false, (449513/1000000)⟩⟩]
def state51 : List Endpoint := [⟨279, false, (449513/1000000)⟩, ⟨247, true, (66669/200000)⟩, ⟨245, true, (39083/100000)⟩, ⟨237, true, (346117/1000000)⟩, ⟨235, true, (213277/500000)⟩, ⟨89, true, (50343/100000)⟩, ⟨18, true, (218033/500000)⟩, ⟨578, false, (34683/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 109, [93, 49, 17], ⟨278, true, (9659/25000)⟩⟩, ⟨.polynomial 4, [17, 88, 85], ⟨349, true, (14839/40000)⟩⟩, ⟨.polynomial 101, [39, 89, 82], ⟨359, true, (71789/200000)⟩⟩, ⟨.polynomial 82, [88, 87, 41], ⟨149, true, (61593/200000)⟩⟩, ⟨.polynomial 83, [87, 85, 26], ⟨156, true, (321269/1000000)⟩⟩, ⟨.polynomial 84, [86, 85, 46], ⟨569, true, (2937/10000)⟩⟩, ⟨.polynomial 85, [110, 20, 54, 62, 84], ⟨28, true, (26299/200000)⟩⟩, ⟨.polynomial 102, [21, 107, 58, 13, 77], ⟨15, true, (39757/250000)⟩⟩]
def state52 : List Endpoint := [⟨15, true, (39757/250000)⟩, ⟨28, true, (26299/200000)⟩, ⟨569, true, (2937/10000)⟩, ⟨156, true, (321269/1000000)⟩, ⟨149, true, (61593/200000)⟩, ⟨359, true, (71789/200000)⟩, ⟨349, true, (14839/40000)⟩, ⟨278, true, (9659/25000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 10, [112, 63, 23, 106, 77], ⟨38, true, (52569/500000)⟩⟩, ⟨.polynomial 87, [98, 33, 64, 97, 40], ⟨138, true, (74321/500000)⟩⟩, ⟨.polynomial 103, [65, 62, 7, 34, 41], ⟨389, true, (134483/1000000)⟩⟩, ⟨.polynomial 88, [22, 105, 112, 13, 90], ⟨457, true, (1782/15625)⟩⟩, ⟨.polynomial 16, [27, 93, 113, 65, 84], ⟨357, true, (173137/1000000)⟩⟩, ⟨.polynomial 18, [114, 55, 27, 94, 85], ⟨578, true, (197147/1000000)⟩⟩, ⟨.polynomial 118, [23, 38, 113, 67, 22], ⟨36, true, (5989/50000)⟩⟩, ⟨.polynomial 89, [24, 69, 114, 10, 23], ⟨16, true, (191043/1000000)⟩⟩]
def state53 : List Endpoint := [⟨16, true, (191043/1000000)⟩, ⟨36, true, (5989/50000)⟩, ⟨578, true, (197147/1000000)⟩, ⟨357, true, (173137/1000000)⟩, ⟨457, true, (1782/15625)⟩, ⟨389, true, (134483/1000000)⟩, ⟨138, true, (74321/500000)⟩, ⟨38, true, (52569/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 110, [25, 56, 115, 10, 24], ⟨69, true, (219673/1000000)⟩⟩, ⟨.polynomial 119, [41, 42, 69, 56, 46], ⟨346, true, (140151/1000000)⟩⟩, ⟨.polynomial 111, [119, 17, 37, 112, 25], ⟨27, true, (220181/1000000)⟩⟩, ⟨.polynomial 112, [120, 36, 38, 100, 26], ⟨67, true, (163491/1000000)⟩⟩, ⟨.polynomial 21, [11, 106, 34, 110, 94], ⟨358, true, (23687/200000)⟩⟩, ⟨.polynomial 22, [66, 17, 121, 34, 94], ⟨129, true, (6139/50000)⟩⟩, ⟨.polynomial 24, [119, 123, 107, 70, 23, 14, 97], ⟨127, true, (200359/1000000)⟩⟩, ⟨.polynomial 25, [114, 32, 111, 34, 5, 15, 101], ⟨146, true, (255297/1000000)⟩⟩]
def state54 : List Endpoint := [⟨146, true, (255297/1000000)⟩, ⟨127, true, (200359/1000000)⟩, ⟨129, true, (6139/50000)⟩, ⟨358, true, (23687/200000)⟩, ⟨67, true, (163491/1000000)⟩, ⟨27, true, (220181/1000000)⟩, ⟨346, true, (140151/1000000)⟩, ⟨69, true, (219673/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 27, [112, 38, 48, 16, 14, 33, 102], ⟨168, true, (4009/25000)⟩⟩, ⟨.polynomial 90, [71, 124, 20, 18, 120, 31, 96], ⟨126, true, (67663/500000)⟩⟩, ⟨.polynomial 114, [107, 17, 44, 40, 13, 125, 54], ⟨356, true, (50843/250000)⟩⟩, ⟨.polynomial 106, [23, 12, 127, 9, 74, 115, 57], ⟨14, true, (139083/500000)⟩⟩, ⟨.polynomial 35, [24, 55, 6, 10, 41, 116, 95], ⟨369, true, (142921/1000000)⟩⟩, ⟨.polynomial 120, [1, 116, 25, 50, 129, 45, 102], ⟨137, true, (208469/1000000)⟩⟩, ⟨.polynomial 115, [22, 117, 112, 51, 130, 17, 66], ⟨59, true, (156837/1000000)⟩⟩, ⟨.polynomial 92, [23, 66, 37, 19, 45, 116, 90], ⟨47, true, (2791/15625)⟩⟩]
def state55 : List Endpoint := [⟨47, true, (2791/15625)⟩, ⟨59, true, (156837/1000000)⟩, ⟨137, true, (208469/1000000)⟩, ⟨369, true, (142921/1000000)⟩, ⟨14, true, (139083/500000)⟩, ⟨356, true, (50843/250000)⟩, ⟨126, true, (67663/500000)⟩, ⟨168, true, (4009/25000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨47, true, (2791/15625)⟩, ⟨59, true, (156837/1000000)⟩, ⟨137, true, (208469/1000000)⟩, ⟨369, true, (142921/1000000)⟩, ⟨356, true, (50843/250000)⟩, ⟨126, true, (67663/500000)⟩, ⟨168, true, (4009/25000)⟩, ⟨146, true, (255297/1000000)⟩, ⟨127, true, (200359/1000000)⟩, ⟨358, true, (23687/200000)⟩, ⟨67, true, (163491/1000000)⟩, ⟨27, true, (220181/1000000)⟩, ⟨346, true, (140151/1000000)⟩, ⟨69, true, (219673/1000000)⟩, ⟨16, true, (191043/1000000)⟩, ⟨36, true, (5989/50000)⟩, ⟨578, true, (197147/1000000)⟩, ⟨357, true, (173137/1000000)⟩, ⟨457, true, (1782/15625)⟩, ⟨389, true, (134483/1000000)⟩, ⟨138, true, (74321/500000)⟩, ⟨38, true, (52569/500000)⟩, ⟨15, true, (39757/250000)⟩, ⟨569, true, (2937/10000)⟩, ⟨149, true, (61593/200000)⟩, ⟨349, true, (14839/40000)⟩, ⟨279, false, (449513/1000000)⟩, ⟨247, true, (66669/200000)⟩, ⟨245, true, (39083/100000)⟩, ⟨237, true, (346117/1000000)⟩, ⟨235, true, (213277/500000)⟩, ⟨89, true, (50343/100000)⟩, ⟨18, true, (218033/500000)⟩, ⟨48, true, (33871/100000)⟩, ⟨13, true, (99273/250000)⟩, ⟨249, true, (14151/20000)⟩, ⟨58, true, (774793/1000000)⟩, ⟨35, true, (360001/500000)⟩, ⟨678, true, (174943/1000000)⟩, ⟨367, true, (15019/125000)⟩, ⟨78, true, (54347/125000)⟩, ⟨167, true, (135269/1000000)⟩, ⟨368, true, (49203/500000)⟩, ⟨689, false, (420273/1000000)⟩, ⟨478, true, (37519/250000)⟩, ⟨179, true, (24393/200000)⟩, ⟨689, true, (4011/20000)⟩, ⟨568, true, (54693/200000)⟩, ⟨17, true, (164353/1000000)⟩, ⟨25, true, (99499/250000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨37, false, (59587/100000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 33, 34, 35, 36, 37, 38, 42, 44, 45, 46, 47, 49, 50, 51, 54, 56, 61, 67, 70, 72, 74, 76, 80, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 93, [32, 75, 31, 76, 90, 44, 50], ⟨189, true, (30671/125000)⟩⟩, ⟨.polynomial 121, [33, 73, 0, 92, 91, 17, 63], ⟨157, true, (46711/500000)⟩⟩, ⟨.polynomial 39, [79, 50, 38, 78, 35, 0, 69], ⟨178, true, (172439/1000000)⟩⟩, ⟨.polynomial 94, [97, 50, 33, 92, 52, 45, 73], ⟨268, true, (120483/1000000)⟩⟩, ⟨.polynomial 42, [41, 49, 26, 82, 38, 76, 60], ⟨79, true, (32247/200000)⟩⟩, ⟨.polynomial 43, [16, 96, 89], ⟨25, true, (406181/1000000)⟩⟩, ⟨.polynomial 44, [21, 98, 18], ⟨34, true, (352931/1000000)⟩⟩, ⟨.polynomial 46, [22, 21, 86], ⟨13, true, (403823/1000000)⟩⟩]
def state56 : List Endpoint := [⟨13, true, (403823/1000000)⟩, ⟨34, true, (352931/1000000)⟩, ⟨25, true, (406181/1000000)⟩, ⟨79, true, (32247/200000)⟩, ⟨268, true, (120483/1000000)⟩, ⟨178, true, (172439/1000000)⟩, ⟨157, true, (46711/500000)⟩, ⟨189, true, (30671/125000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 48, [8, 99, 26], ⟨45, true, (48209/125000)⟩⟩, ⟨.polynomial 96, [9, 4, 84], ⟨49, true, (432859/1000000)⟩⟩, ⟨.polynomial 50, [101, 20, 83], ⟨56, true, (349491/1000000)⟩⟩, ⟨.polynomial 122, [0, 74, 100], ⟨568, false, (86423/200000)⟩⟩, ⟨.polynomial 51, [26, 101, 18], ⟨18, true, (444403/1000000)⟩⟩, ⟨.polynomial 97, [102, 26, 59], ⟨89, true, (513223/1000000)⟩⟩, ⟨.polynomial 56, [98, 22, 12], ⟨125, true, (386781/1000000)⟩⟩, ⟨.polynomial 58, [32, 93, 87], ⟨359, true, (359137/1000000)⟩⟩]
def state57 : List Endpoint := [⟨359, true, (359137/1000000)⟩, ⟨125, true, (386781/1000000)⟩, ⟨89, true, (513223/1000000)⟩, ⟨18, true, (444403/1000000)⟩, ⟨568, false, (86423/200000)⟩, ⟨56, true, (349491/1000000)⟩, ⟨49, true, (432859/1000000)⟩, ⟨45, true, (48209/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 99, [34, 92, 14], ⟨145, true, (30047/100000)⟩⟩, ⟨.polynomial 59, [15, 90, 58], ⟨156, true, (321691/1000000)⟩⟩, ⟨.polynomial 60, [16, 34, 15], ⟨158, true, (14469/31250)⟩⟩, ⟨.polynomial 117, [30, 45], ⟨29, true, (15429/125000)⟩⟩, ⟨.polynomial 62, [12, 71], ⟨17, true, (84303/500000)⟩⟩, ⟨.polynomial 100, [44, 64], ⟨589, true, (2163/12500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [93, 106, 113, 33, 13, 50], ⟨457, true, (28689/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [92, 102, 37, 38, 59, 32, 4], ⟨568, true, (276251/1000000)⟩⟩]
def state58 : List Endpoint := [⟨568, true, (276251/1000000)⟩, ⟨457, true, (28689/250000)⟩, ⟨589, true, (2163/12500)⟩, ⟨17, true, (84303/500000)⟩, ⟨29, true, (15429/125000)⟩, ⟨158, true, (14469/31250)⟩, ⟨156, true, (321691/1000000)⟩, ⟨145, true, (30047/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [93, 103, 38, 39, 19, 102, 69], ⟨679, true, (108139/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [94, 104, 39, 40, 11, 44, 24], ⟨689, true, (2093/10000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [77, 65, 36, 41, 59, 106, 70], ⟨468, true, (77009/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [94, 4, 118, 27, 117, 51, 101], ⟨179, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [92, 101, 38, 119, 65, 32], ⟨357, true, (8683/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [93, 102, 39, 120, 21, 85, 108], ⟨137, false, (8929/20000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [94, 103, 40, 121, 63, 107, 3], ⟨478, true, (75343/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [95, 104, 41, 122, 67, 7], ⟨578, true, (197671/1000000)⟩⟩]
def state59 : List Endpoint := [⟨578, true, (197671/1000000)⟩, ⟨478, true, (75343/500000)⟩, ⟨137, false, (8929/20000)⟩, ⟨357, true, (8683/50000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨468, true, (77009/500000)⟩, ⟨689, true, (2093/10000)⟩, ⟨679, true, (108139/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [95, 8, 121, 21, 54, 19], ⟨16, true, (48623/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [96, 9, 122, 22, 34, 19], ⟨69, true, (693/3125)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [97, 10, 123, 23, 104, 43], ⟨356, false, (190121/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [98, 11, 124, 24, 103, 19, 54], ⟨369, false, (31303/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [99, 12, 125, 25, 126, 110, 35], ⟨169, true, (76943/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [100, 13, 126, 26, 99, 15], ⟨689, false, (206857/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [101, 6, 78, 129, 101], ⟨78, false, (116787/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 77, 128, 49, 133, 68, 127], ⟨236, true, (2083/15625)⟩⟩]
def state60 : List Endpoint := [⟨236, true, (2083/15625)⟩, ⟨78, false, (116787/200000)⟩, ⟨689, false, (206857/500000)⟩, ⟨169, true, (76943/500000)⟩, ⟨369, false, (31303/100000)⟩, ⟨356, false, (190121/500000)⟩, ⟨69, true, (693/3125)⟩, ⟨16, true, (48623/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨236, true, (2083/15625)⟩, ⟨78, false, (116787/200000)⟩, ⟨689, false, (206857/500000)⟩, ⟨169, true, (76943/500000)⟩, ⟨369, false, (31303/100000)⟩, ⟨356, false, (190121/500000)⟩, ⟨69, true, (693/3125)⟩, ⟨16, true, (48623/250000)⟩, ⟨478, true, (75343/500000)⟩, ⟨137, false, (8929/20000)⟩, ⟨357, true, (8683/50000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨468, true, (77009/500000)⟩, ⟨689, true, (2093/10000)⟩, ⟨679, true, (108139/1000000)⟩, ⟨568, true, (276251/1000000)⟩, ⟨457, true, (28689/250000)⟩, ⟨17, true, (84303/500000)⟩, ⟨29, true, (15429/125000)⟩, ⟨156, true, (321691/1000000)⟩, ⟨145, true, (30047/100000)⟩, ⟨125, true, (386781/1000000)⟩, ⟨18, true, (444403/1000000)⟩, ⟨568, false, (86423/200000)⟩, ⟨56, true, (349491/1000000)⟩, ⟨49, true, (432859/1000000)⟩, ⟨13, true, (403823/1000000)⟩, ⟨34, true, (352931/1000000)⟩, ⟨25, true, (406181/1000000)⟩, ⟨268, true, (120483/1000000)⟩, ⟨157, true, (46711/500000)⟩, ⟨47, true, (2791/15625)⟩, ⟨59, true, (156837/1000000)⟩, ⟨137, true, (208469/1000000)⟩, ⟨369, true, (142921/1000000)⟩, ⟨356, true, (50843/250000)⟩, ⟨126, true, (67663/500000)⟩, ⟨168, true, (4009/25000)⟩, ⟨146, true, (255297/1000000)⟩, ⟨358, true, (23687/200000)⟩, ⟨346, true, (140151/1000000)⟩, ⟨36, true, (5989/50000)⟩, ⟨138, true, (74321/500000)⟩, ⟨38, true, (52569/500000)⟩, ⟨149, true, (61593/200000)⟩, ⟨349, true, (14839/40000)⟩, ⟨247, true, (66669/200000)⟩, ⟨245, true, (39083/100000)⟩, ⟨48, true, (33871/100000)⟩, ⟨249, true, (14151/20000)⟩, ⟨58, true, (774793/1000000)⟩, ⟨35, true, (360001/500000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨37, false, (59587/100000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 25, 27, 28, 29, 30, 32, 33, 34, 36, 38, 40, 41, 42, 43, 44, 45, 46, 47, 49, 52, 55, 60, 61, 64, 65, 67, 68, 73, 75, 76, 77, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [63, 81, 36, 0, 47, 84, 20], ⟨456, true, (102733/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [64, 82, 37, 1, 50, 46, 45], ⟨469, true, (189221/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 40, 38, 90, 92, 84, 44], ⟨368, true, (49483/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [62, 40, 32, 39, 49, 81, 11], ⟨467, true, (74561/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [61, 78, 84, 14, 85, 23, 7], ⟨167, true, (33989/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [61, 35, 83, 21, 32, 56, 31], ⟨37, true, (429087/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [62, 36, 84, 22, 54, 56, 28], ⟨78, true, (13721/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [63, 37, 85, 23, 47, 42, 88], ⟨367, true, (24189/200000)⟩⟩]
def state61 : List Endpoint := [⟨367, true, (24189/200000)⟩, ⟨78, true, (13721/31250)⟩, ⟨37, true, (429087/1000000)⟩, ⟨167, true, (33989/250000)⟩, ⟨467, true, (74561/500000)⟩, ⟨368, true, (49483/500000)⟩, ⟨469, true, (189221/500000)⟩, ⟨456, true, (102733/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [64, 38, 86, 24, 20, 23, 45], ⟨678, true, (177059/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [64, 4, 84, 39, 93, 92, 49], ⟨347, true, (37039/200000)⟩⟩, ⟨.polynomial 66, [2, 85], ⟨35, true, (144159/200000)⟩⟩, ⟨.polynomial 67, [86, 2], ⟨58, true, (776909/1000000)⟩⟩, ⟨.polynomial 68, [97, 26], ⟨249, true, (707989/1000000)⟩⟩, ⟨.polynomial 70, [54, 20, 94], ⟨13, true, (50909/125000)⟩⟩, ⟨.polynomial 71, [45, 107, 30], ⟨45, true, (19319/50000)⟩⟩, ⟨.polynomial 72, [109, 106, 27], ⟨48, true, (170009/500000)⟩⟩]
def state62 : List Endpoint := [⟨48, true, (170009/500000)⟩, ⟨45, true, (19319/50000)⟩, ⟨13, true, (50909/125000)⟩, ⟨249, true, (707989/1000000)⟩, ⟨58, true, (776909/1000000)⟩, ⟨35, true, (144159/200000)⟩, ⟨347, true, (37039/200000)⟩, ⟨678, true, (177059/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 107, [81, 109, 9], ⟨578, false, (171267/500000)⟩⟩, ⟨.polynomial 74, [24, 108, 54], ⟨18, true, (111963/250000)⟩⟩, ⟨.polynomial 75, [109, 24, 31], ⟨89, true, (26203/50000)⟩⟩, ⟨.polynomial 76, [19, 106, 54], ⟨235, true, (107421/250000)⟩⟩, ⟨.polynomial 77, [20, 105, 12], ⟨237, true, (347257/1000000)⟩⟩, ⟨.polynomial 3, [109, 108, 20], ⟨245, true, (195733/500000)⟩⟩, ⟨.polynomial 79, [110, 107, 18], ⟨247, true, (167561/500000)⟩⟩, ⟨.polynomial 108, [84, 0, 100], ⟨279, false, (55967/125000)⟩⟩]
def state63 : List Endpoint := [⟨279, false, (55967/125000)⟩, ⟨247, true, (167561/500000)⟩, ⟨245, true, (195733/500000)⟩, ⟨237, true, (347257/1000000)⟩, ⟨235, true, (107421/250000)⟩, ⟨89, true, (26203/50000)⟩, ⟨18, true, (111963/250000)⟩, ⟨578, false, (171267/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 109, [109, 53, 15], ⟨278, true, (195271/500000)⟩⟩, ⟨.polynomial 4, [15, 105, 102], ⟨349, true, (74239/200000)⟩⟩, ⟨.polynomial 123, [36, 59, 56], ⟨135, true, (475551/1000000)⟩⟩, ⟨.polynomial 101, [37, 107, 101], ⟨359, true, (17983/50000)⟩⟩, ⟨.polynomial 82, [106, 105, 39], ⟨149, true, (307973/1000000)⟩⟩, ⟨.polynomial 83, [59, 104, 24], ⟨156, true, (161189/500000)⟩⟩, ⟨.polynomial 84, [105, 104, 44], ⟨569, true, (294139/1000000)⟩⟩, ⟨.polynomial 85, [127, 19, 59, 74, 103], ⟨28, true, (33209/250000)⟩⟩]
def state64 : List Endpoint := [⟨28, true, (33209/250000)⟩, ⟨569, true, (294139/1000000)⟩, ⟨156, true, (161189/500000)⟩, ⟨149, true, (307973/1000000)⟩, ⟨359, true, (17983/50000)⟩, ⟨135, true, (475551/1000000)⟩, ⟨349, true, (74239/200000)⟩, ⟨278, true, (195271/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 102, [20, 124, 64, 14, 96], ⟨15, true, (81461/500000)⟩⟩, ⟨.polynomial 87, [6, 30, 72, 114, 38], ⟨138, true, (152739/1000000)⟩⟩, ⟨.polynomial 103, [73, 68, 6, 31, 39], ⟨389, true, (221/1600)⟩⟩, ⟨.polynomial 88, [20, 121, 128, 13, 108], ⟨457, true, (22991/200000)⟩⟩, ⟨.polynomial 16, [25, 111, 129, 71, 102], ⟨357, true, (173809/1000000)⟩⟩, ⟨.polynomial 18, [130, 52, 25, 112, 103], ⟨578, true, (198069/1000000)⟩⟩, ⟨.polynomial 118, [62, 35, 129, 73, 61], ⟨36, true, (30953/250000)⟩⟩, ⟨.polynomial 89, [63, 76, 130, 9, 62], ⟨16, true, (4977/25000)⟩⟩]
def state65 : List Endpoint := [⟨16, true, (4977/25000)⟩, ⟨36, true, (30953/250000)⟩, ⟨578, true, (198069/1000000)⟩, ⟨357, true, (173809/1000000)⟩, ⟨457, true, (22991/200000)⟩, ⟨389, true, (221/1600)⟩, ⟨138, true, (152739/1000000)⟩, ⟨15, true, (81461/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨16, true, (4977/25000)⟩, ⟨36, true, (30953/250000)⟩, ⟨578, true, (198069/1000000)⟩, ⟨357, true, (173809/1000000)⟩, ⟨457, true, (22991/200000)⟩, ⟨389, true, (221/1600)⟩, ⟨138, true, (152739/1000000)⟩, ⟨15, true, (81461/500000)⟩, ⟨28, true, (33209/250000)⟩, ⟨569, true, (294139/1000000)⟩, ⟨156, true, (161189/500000)⟩, ⟨149, true, (307973/1000000)⟩, ⟨349, true, (74239/200000)⟩, ⟨278, true, (195271/500000)⟩, ⟨279, false, (55967/125000)⟩, ⟨247, true, (167561/500000)⟩, ⟨245, true, (195733/500000)⟩, ⟨237, true, (347257/1000000)⟩, ⟨235, true, (107421/250000)⟩, ⟨89, true, (26203/50000)⟩, ⟨18, true, (111963/250000)⟩, ⟨578, false, (171267/500000)⟩, ⟨48, true, (170009/500000)⟩, ⟨45, true, (19319/50000)⟩, ⟨13, true, (50909/125000)⟩, ⟨249, true, (707989/1000000)⟩, ⟨58, true, (776909/1000000)⟩, ⟨35, true, (144159/200000)⟩, ⟨347, true, (37039/200000)⟩, ⟨678, true, (177059/1000000)⟩, ⟨367, true, (24189/200000)⟩, ⟨78, true, (13721/31250)⟩, ⟨37, true, (429087/1000000)⟩, ⟨167, true, (33989/250000)⟩, ⟨368, true, (49483/500000)⟩, ⟨469, true, (189221/500000)⟩, ⟨236, true, (2083/15625)⟩, ⟨78, false, (116787/200000)⟩, ⟨689, false, (206857/500000)⟩, ⟨369, false, (31303/100000)⟩, ⟨478, true, (75343/500000)⟩, ⟨137, false, (8929/20000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨468, true, (77009/500000)⟩, ⟨689, true, (2093/10000)⟩, ⟨568, true, (276251/1000000)⟩, ⟨17, true, (84303/500000)⟩, ⟨29, true, (15429/125000)⟩, ⟨125, true, (386781/1000000)⟩, ⟨568, false, (86423/200000)⟩, ⟨56, true, (349491/1000000)⟩, ⟨49, true, (432859/1000000)⟩, ⟨25, true, (406181/1000000)⟩, ⟨369, true, (142921/1000000)⟩, ⟨358, true, (23687/200000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨37, false, (59587/100000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (259264254913/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 40, 41, 42, 44, 48, 49, 51, 52, 53, 55, 57, 58, 61, 63, 64, 65, 68, 74, 79, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 110, [50, 44, 94, 9, 49], ⟨69, true, (29073/125000)⟩⟩, ⟨.polynomial 119, [35, 36, 54, 44, 39], ⟨346, true, (28747/200000)⟩⟩, ⟨.polynomial 111, [98, 15, 33, 91, 23], ⟨27, true, (45049/200000)⟩⟩, ⟨.polynomial 112, [99, 32, 34, 81, 24], ⟨67, true, (167283/1000000)⟩⟩, ⟨.polynomial 124, [12, 58, 30, 97, 67], ⟨38, true, (52773/500000)⟩⟩, ⟨.polynomial 21, [0, 87, 31, 90, 76], ⟨358, true, (4751/40000)⟩⟩, ⟨.polynomial 22, [53, 17, 101, 31, 76], ⟨129, true, (7793/62500)⟩⟩, ⟨.polynomial 24, [99, 103, 88, 59, 22, 14, 79], ⟨127, true, (203763/1000000)⟩⟩]
def state66 : List Endpoint := [⟨127, true, (203763/1000000)⟩, ⟨129, true, (7793/62500)⟩, ⟨358, true, (4751/40000)⟩, ⟨38, true, (52773/500000)⟩, ⟨67, true, (167283/1000000)⟩, ⟨27, true, (45049/200000)⟩, ⟨346, true, (28747/200000)⟩, ⟨69, true, (29073/125000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 25, [94, 58, 92, 31, 6, 15, 83], ⟨146, true, (260433/1000000)⟩⟩, ⟨.polynomial 27, [93, 35, 43, 16, 15, 59, 84], ⟨168, true, (40951/250000)⟩⟩, ⟨.polynomial 90, [58, 104, 20, 18, 100, 30, 78], ⟨126, true, (8607/62500)⟩⟩, ⟨.polynomial 114, [89, 6, 41, 37, 14, 105, 48], ⟨356, true, (41081/200000)⟩⟩, ⟨.polynomial 106, [23, 13, 107, 10, 63, 96, 51], ⟨14, true, (58623/200000)⟩⟩, ⟨.polynomial 35, [24, 49, 6, 11, 38, 97, 78], ⟨369, true, (35979/250000)⟩⟩, ⟨.polynomial 120, [1, 97, 25, 46, 109, 42, 84], ⟨137, true, (106029/500000)⟩⟩, ⟨.polynomial 115, [22, 98, 94, 47, 110, 18, 56], ⟨59, true, (159527/1000000)⟩⟩]
def state67 : List Endpoint := [⟨59, true, (159527/1000000)⟩, ⟨137, true, (106029/500000)⟩, ⟨369, true, (35979/250000)⟩, ⟨14, true, (58623/200000)⟩, ⟨356, true, (41081/200000)⟩, ⟨126, true, (8607/62500)⟩, ⟨168, true, (40951/250000)⟩, ⟨146, true, (260433/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 92, [23, 56, 36, 20, 42, 97, 73], ⟨47, true, (3637/20000)⟩⟩, ⟨.polynomial 93, [37, 97, 36, 98, 112, 57, 72], ⟨189, true, (126403/500000)⟩⟩, ⟨.polynomial 121, [38, 95, 0, 114, 113, 20, 85], ⟨157, true, (19113/200000)⟩⟩, ⟨.polynomial 39, [101, 65, 45, 100, 41, 0, 91], ⟨178, true, (174531/1000000)⟩⟩, ⟨.polynomial 94, [119, 65, 38, 114, 72, 54, 95], ⟨268, true, (15289/125000)⟩⟩, ⟨.polynomial 42, [48, 63, 28, 104, 45, 98, 82], ⟨79, true, (81433/500000)⟩⟩, ⟨.polynomial 43, [19, 118, 111], ⟨25, true, (82249/200000)⟩⟩, ⟨.polynomial 44, [24, 120, 21], ⟨34, true, (360547/1000000)⟩⟩]
def state68 : List Endpoint := [⟨34, true, (360547/1000000)⟩, ⟨25, true, (82249/200000)⟩, ⟨79, true, (81433/500000)⟩, ⟨268, true, (15289/125000)⟩, ⟨178, true, (174531/1000000)⟩, ⟨157, true, (19113/200000)⟩, ⟨189, true, (126403/500000)⟩, ⟨47, true, (3637/20000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 46, [25, 24, 108], ⟨13, true, (103973/250000)⟩⟩, ⟨.polynomial 48, [8, 121, 29], ⟨45, true, (77961/200000)⟩⟩, ⟨.polynomial 96, [9, 4, 106], ⟨49, true, (109429/250000)⟩⟩, ⟨.polynomial 50, [123, 23, 105], ⟨56, true, (353283/1000000)⟩⟩, ⟨.polynomial 122, [0, 96, 122], ⟨568, false, (428323/1000000)⟩⟩, ⟨.polynomial 51, [29, 123, 19], ⟨18, true, (113971/250000)⟩⟩, ⟨.polynomial 97, [124, 29, 74], ⟨89, true, (133721/250000)⟩⟩, ⟨.polynomial 56, [120, 23, 12], ⟨125, true, (49041/125000)⟩⟩]
def state69 : List Endpoint := [⟨125, true, (49041/125000)⟩, ⟨89, true, (133721/250000)⟩, ⟨18, true, (113971/250000)⟩, ⟨568, false, (428323/1000000)⟩, ⟨56, true, (353283/1000000)⟩, ⟨49, true, (109429/250000)⟩, ⟨45, true, (77961/200000)⟩, ⟨13, true, (103973/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨125, true, (49041/125000)⟩, ⟨89, true, (133721/250000)⟩, ⟨18, true, (113971/250000)⟩, ⟨568, false, (428323/1000000)⟩, ⟨56, true, (353283/1000000)⟩, ⟨49, true, (109429/250000)⟩, ⟨45, true, (77961/200000)⟩, ⟨13, true, (103973/250000)⟩, ⟨34, true, (360547/1000000)⟩, ⟨25, true, (82249/200000)⟩, ⟨79, true, (81433/500000)⟩, ⟨268, true, (15289/125000)⟩, ⟨178, true, (174531/1000000)⟩, ⟨157, true, (19113/200000)⟩, ⟨189, true, (126403/500000)⟩, ⟨47, true, (3637/20000)⟩, ⟨59, true, (159527/1000000)⟩, ⟨137, true, (106029/500000)⟩, ⟨369, true, (35979/250000)⟩, ⟨356, true, (41081/200000)⟩, ⟨126, true, (8607/62500)⟩, ⟨168, true, (40951/250000)⟩, ⟨146, true, (260433/1000000)⟩, ⟨358, true, (4751/40000)⟩, ⟨38, true, (52773/500000)⟩, ⟨67, true, (167283/1000000)⟩, ⟨27, true, (45049/200000)⟩, ⟨346, true, (28747/200000)⟩, ⟨16, true, (4977/25000)⟩, ⟨36, true, (30953/250000)⟩, ⟨578, true, (198069/1000000)⟩, ⟨357, true, (173809/1000000)⟩, ⟨457, true, (22991/200000)⟩, ⟨389, true, (221/1600)⟩, ⟨138, true, (152739/1000000)⟩, ⟨15, true, (81461/500000)⟩, ⟨569, true, (294139/1000000)⟩, ⟨149, true, (307973/1000000)⟩, ⟨349, true, (74239/200000)⟩, ⟨279, false, (55967/125000)⟩, ⟨247, true, (167561/500000)⟩, ⟨245, true, (195733/500000)⟩, ⟨237, true, (347257/1000000)⟩, ⟨48, true, (170009/500000)⟩, ⟨249, true, (707989/1000000)⟩, ⟨58, true, (776909/1000000)⟩, ⟨35, true, (144159/200000)⟩, ⟨678, true, (177059/1000000)⟩, ⟨367, true, (24189/200000)⟩, ⟨78, true, (13721/31250)⟩, ⟨167, true, (33989/250000)⟩, ⟨689, false, (206857/500000)⟩, ⟨478, true, (75343/500000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨37, false, (59587/100000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 41, 43, 44, 46, 47, 48, 49, 54, 57, 58, 59, 61, 62, 63, 65, 70, 72, 74, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 58, [31, 82, 76], ⟨359, true, (359809/1000000)⟩⟩, ⟨.polynomial 99, [33, 81, 14], ⟨145, true, (1897/6250)⟩⟩, ⟨.polynomial 59, [15, 79, 52], ⟨156, true, (324521/1000000)⟩⟩, ⟨.polynomial 60, [16, 33, 15], ⟨158, true, (93633/200000)⟩⟩, ⟨.polynomial 117, [30, 43], ⟨29, true, (63331/500000)⟩⟩, ⟨.polynomial 62, [12, 60], ⟨17, true, (86823/500000)⟩⟩, ⟨.polynomial 100, [42, 57], ⟨589, true, (35037/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [82, 95, 101, 33, 13, 48], ⟨457, true, (115461/1000000)⟩⟩]
def state70 : List Endpoint := [⟨457, true, (115461/1000000)⟩, ⟨589, true, (35037/200000)⟩, ⟨17, true, (86823/500000)⟩, ⟨29, true, (63331/500000)⟩, ⟨158, true, (93633/200000)⟩, ⟨156, true, (324521/1000000)⟩, ⟨145, true, (1897/6250)⟩, ⟨359, true, (359809/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [81, 91, 36, 37, 53, 31, 4], ⟨568, true, (279909/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [82, 92, 37, 38, 19, 91, 62], ⟨679, true, (21711/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [83, 93, 38, 39, 11, 43, 24], ⟨689, true, (216941/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [66, 59, 36, 40, 54, 95, 63], ⟨468, true, (155123/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [83, 4, 106, 27, 105, 49, 90], ⟨179, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [81, 90, 38, 107, 59, 32], ⟨357, true, (174191/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [82, 91, 39, 108, 21, 74, 97], ⟨137, false, (444181/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [83, 92, 40, 109, 58, 96, 3], ⟨478, true, (7557/50000)⟩⟩]
def state71 : List Endpoint := [⟨478, true, (7557/50000)⟩, ⟨137, false, (444181/1000000)⟩, ⟨357, true, (174191/1000000)⟩, ⟨179, true, (60987/500000)⟩, ⟨468, true, (155123/1000000)⟩, ⟨689, true, (216941/1000000)⟩, ⟨679, true, (21711/200000)⟩, ⟨568, true, (279909/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [84, 93, 41, 110, 61, 7], ⟨578, true, (198757/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [84, 8, 109, 21, 52, 19], ⟨16, true, (201471/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [85, 9, 110, 22, 34, 19], ⟨69, true, (233021/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [86, 10, 111, 23, 93, 42], ⟨356, false, (375839/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [87, 11, 112, 24, 92, 19, 53], ⟨369, false, (6147/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [88, 12, 113, 25, 114, 99, 35], ⟨169, true, (157551/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [89, 13, 114, 26, 88, 15], ⟨689, false, (204847/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [90, 6, 72, 117, 90], ⟨78, false, (582849/1000000)⟩⟩]
def state72 : List Endpoint := [⟨78, false, (582849/1000000)⟩, ⟨689, false, (204847/500000)⟩, ⟨169, true, (157551/1000000)⟩, ⟨369, false, (6147/20000)⟩, ⟨356, false, (375839/1000000)⟩, ⟨69, true, (233021/1000000)⟩, ⟨16, true, (201471/1000000)⟩, ⟨578, true, (198757/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [91, 7, 73, 118, 98, 47], ⟨357, false, (3263/10000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 72, 117, 50, 122, 67, 116], ⟨236, true, (133569/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [91, 109, 46, 0, 67, 112, 24], ⟨456, true, (206251/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [92, 110, 47, 1, 71, 65, 64], ⟨469, true, (378789/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [92, 50, 48, 118, 119, 112, 62], ⟨368, true, (19881/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [90, 50, 40, 49, 69, 109, 13], ⟨467, true, (150719/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [89, 106, 112, 16, 113, 27, 8], ⟨167, true, (2144/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [89, 44, 111, 23, 39, 77, 38], ⟨37, true, (218271/500000)⟩⟩]
def state73 : List Endpoint := [⟨37, true, (218271/500000)⟩, ⟨167, true, (2144/15625)⟩, ⟨467, true, (150719/1000000)⟩, ⟨368, true, (19881/200000)⟩, ⟨469, true, (378789/1000000)⟩, ⟨456, true, (206251/1000000)⟩, ⟨236, true, (133569/1000000)⟩, ⟨357, false, (3263/10000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨37, true, (218271/500000)⟩, ⟨167, true, (2144/15625)⟩, ⟨467, true, (150719/1000000)⟩, ⟨368, true, (19881/200000)⟩, ⟨469, true, (378789/1000000)⟩, ⟨456, true, (206251/1000000)⟩, ⟨236, true, (133569/1000000)⟩, ⟨357, false, (3263/10000)⟩, ⟨78, false, (582849/1000000)⟩, ⟨689, false, (204847/500000)⟩, ⟨369, false, (6147/20000)⟩, ⟨356, false, (375839/1000000)⟩, ⟨69, true, (233021/1000000)⟩, ⟨16, true, (201471/1000000)⟩, ⟨478, true, (7557/50000)⟩, ⟨137, false, (444181/1000000)⟩, ⟨357, true, (174191/1000000)⟩, ⟨179, true, (60987/500000)⟩, ⟨468, true, (155123/1000000)⟩, ⟨689, true, (216941/1000000)⟩, ⟨679, true, (21711/200000)⟩, ⟨568, true, (279909/1000000)⟩, ⟨457, true, (115461/1000000)⟩, ⟨17, true, (86823/500000)⟩, ⟨29, true, (63331/500000)⟩, ⟨125, true, (49041/125000)⟩, ⟨18, true, (113971/250000)⟩, ⟨568, false, (428323/1000000)⟩, ⟨56, true, (353283/1000000)⟩, ⟨49, true, (109429/250000)⟩, ⟨25, true, (82249/200000)⟩, ⟨268, true, (15289/125000)⟩, ⟨157, true, (19113/200000)⟩, ⟨47, true, (3637/20000)⟩, ⟨59, true, (159527/1000000)⟩, ⟨137, true, (106029/500000)⟩, ⟨369, true, (35979/250000)⟩, ⟨356, true, (41081/200000)⟩, ⟨168, true, (40951/250000)⟩, ⟨358, true, (4751/40000)⟩, ⟨38, true, (52773/500000)⟩, ⟨346, true, (28747/200000)⟩, ⟨36, true, (30953/250000)⟩, ⟨48, true, (170009/500000)⟩, ⟨58, true, (776909/1000000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨37, false, (59587/100000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 32, 34, 35, 36, 37, 41, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56, 59, 61, 75, 77, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [49, 32, 71, 22, 43, 44, 26], ⟨78, true, (442903/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [50, 33, 72, 23, 42, 38, 75], ⟨367, true, (2443/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [51, 34, 73, 24, 20, 23, 40], ⟨678, true, (179139/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [51, 4, 71, 35, 80, 79, 44], ⟨347, true, (23219/125000)⟩⟩, ⟨.polynomial 66, [2, 72], ⟨35, true, (361/500)⟩⟩, ⟨.polynomial 67, [73, 2], ⟨58, true, (778989/1000000)⟩⟩, ⟨.polynomial 68, [84, 26], ⟨249, true, (141681/200000)⟩⟩, ⟨.polynomial 70, [49, 20, 81], ⟨13, true, (418283/1000000)⟩⟩]
def state74 : List Endpoint := [⟨13, true, (418283/1000000)⟩, ⟨249, true, (141681/200000)⟩, ⟨58, true, (778989/1000000)⟩, ⟨35, true, (361/500)⟩, ⟨347, true, (23219/125000)⟩, ⟨678, true, (179139/1000000)⟩, ⟨367, true, (2443/20000)⟩, ⟨78, true, (442903/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 71, [41, 93, 30], ⟨45, true, (390311/1000000)⟩⟩, ⟨.polynomial 72, [95, 92, 27], ⟨48, true, (341123/1000000)⟩⟩, ⟨.polynomial 107, [68, 95, 9], ⟨578, false, (338703/1000000)⟩⟩, ⟨.polynomial 74, [24, 94, 49], ⟨18, true, (18331/40000)⟩⟩, ⟨.polynomial 75, [95, 24, 31], ⟨89, true, (271481/500000)⟩⟩, ⟨.polynomial 76, [19, 93, 50], ⟨235, true, (215987/500000)⟩⟩, ⟨.polynomial 77, [20, 92, 12], ⟨237, true, (348719/1000000)⟩⟩, ⟨.polynomial 3, [96, 95, 20], ⟨245, true, (392251/1000000)⟩⟩]
def state75 : List Endpoint := [⟨245, true, (392251/1000000)⟩, ⟨237, true, (348719/1000000)⟩, ⟨235, true, (215987/500000)⟩, ⟨89, true, (271481/500000)⟩, ⟨18, true, (18331/40000)⟩, ⟨578, false, (338703/1000000)⟩, ⟨48, true, (341123/1000000)⟩, ⟨45, true, (390311/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 79, [97, 94, 18], ⟨247, true, (336719/1000000)⟩⟩, ⟨.polynomial 108, [71, 0, 87], ⟨279, false, (446139/1000000)⟩⟩, ⟨.polynomial 109, [96, 49, 15], ⟨278, true, (394451/1000000)⟩⟩, ⟨.polynomial 4, [15, 92, 89], ⟨349, true, (46469/125000)⟩⟩, ⟨.polynomial 123, [36, 55, 52], ⟨135, true, (240907/500000)⟩⟩, ⟨.polynomial 101, [37, 94, 88], ⟨359, true, (360191/1000000)⟩⟩, ⟨.polynomial 82, [93, 92, 39], ⟨149, true, (153987/500000)⟩⟩, ⟨.polynomial 83, [55, 91, 24], ⟨156, true, (325781/1000000)⟩⟩]
def state76 : List Endpoint := [⟨156, true, (325781/1000000)⟩, ⟨149, true, (153987/500000)⟩, ⟨359, true, (360191/1000000)⟩, ⟨135, true, (240907/500000)⟩, ⟨349, true, (46469/125000)⟩, ⟨278, true, (394451/1000000)⟩, ⟨279, false, (446139/1000000)⟩, ⟨247, true, (336719/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 84, [92, 91, 44], ⟨569, true, (58911/200000)⟩⟩, ⟨.polynomial 85, [113, 19, 55, 65, 90], ⟨28, true, (133869/1000000)⟩⟩, ⟨.polynomial 102, [20, 110, 60, 14, 83], ⟨15, true, (83211/500000)⟩⟩, ⟨.polynomial 87, [6, 30, 66, 101, 38], ⟨138, true, (19603/125000)⟩⟩, ⟨.polynomial 103, [67, 64, 6, 31, 39], ⟨389, true, (140747/1000000)⟩⟩, ⟨.polynomial 88, [20, 108, 114, 13, 95], ⟨457, true, (28913/250000)⟩⟩, ⟨.polynomial 16, [25, 98, 115, 67, 89], ⟨357, true, (87209/500000)⟩⟩, ⟨.polynomial 18, [116, 52, 25, 99, 90], ⟨578, true, (49787/250000)⟩⟩]
def state77 : List Endpoint := [⟨578, true, (49787/250000)⟩, ⟨357, true, (87209/500000)⟩, ⟨457, true, (28913/250000)⟩, ⟨389, true, (140747/1000000)⟩, ⟨138, true, (19603/125000)⟩, ⟨15, true, (83211/500000)⟩, ⟨28, true, (133869/1000000)⟩, ⟨569, true, (58911/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 118, [60, 35, 115, 69, 59], ⟨36, true, (31647/250000)⟩⟩, ⟨.polynomial 89, [61, 71, 116, 9, 60], ⟨16, true, (205841/1000000)⟩⟩, ⟨.polynomial 110, [62, 53, 117, 9, 61], ⟨69, true, (242889/1000000)⟩⟩, ⟨.polynomial 119, [38, 39, 71, 53, 44], ⟨346, true, (146397/1000000)⟩⟩, ⟨.polynomial 111, [121, 17, 35, 115, 25], ⟨27, true, (114959/500000)⟩⟩, ⟨.polynomial 112, [122, 34, 36, 105, 26], ⟨67, true, (85399/500000)⟩⟩, ⟨.polynomial 124, [12, 77, 32, 120, 91], ⟨38, true, (5299/50000)⟩⟩, ⟨.polynomial 21, [0, 111, 33, 114, 100], ⟨358, true, (119113/1000000)⟩⟩]
def state78 : List Endpoint := [⟨358, true, (119113/1000000)⟩, ⟨38, true, (5299/50000)⟩, ⟨67, true, (85399/500000)⟩, ⟨27, true, (114959/500000)⟩, ⟨346, true, (146397/1000000)⟩, ⟨69, true, (242889/1000000)⟩, ⟨16, true, (205841/1000000)⟩, ⟨36, true, (31647/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 22, [64, 17, 124, 33, 100], ⟨129, true, (125929/1000000)⟩⟩, ⟨.polynomial 25, [117, 69, 115, 32, 5, 14, 106], ⟨146, true, (26403/100000)⟩⟩, ⟨.polynomial 27, [116, 36, 45, 15, 14, 70, 107], ⟨168, true, (166849/1000000)⟩⟩, ⟨.polynomial 90, [68, 126, 19, 17, 123, 31, 101], ⟨126, true, (17539/125000)⟩⟩, ⟨.polynomial 114, [112, 5, 42, 38, 13, 127, 52], ⟨356, true, (51999/250000)⟩⟩, ⟨.polynomial 106, [22, 12, 129, 9, 74, 119, 55], ⟨14, true, (303589/1000000)⟩⟩, ⟨.polynomial 35, [23, 52, 5, 10, 39, 120, 101], ⟨369, true, (28929/200000)⟩⟩, ⟨.polynomial 120, [1, 120, 24, 47, 131, 43, 107], ⟨137, true, (216047/1000000)⟩⟩]
def state79 : List Endpoint := [⟨137, true, (216047/1000000)⟩, ⟨369, true, (28929/200000)⟩, ⟨14, true, (303589/1000000)⟩, ⟨356, true, (51999/250000)⟩, ⟨126, true, (17539/125000)⟩, ⟨168, true, (166849/1000000)⟩, ⟨146, true, (26403/100000)⟩, ⟨129, true, (125929/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨137, true, (216047/1000000)⟩, ⟨369, true, (28929/200000)⟩, ⟨356, true, (51999/250000)⟩, ⟨126, true, (17539/125000)⟩, ⟨168, true, (166849/1000000)⟩, ⟨146, true, (26403/100000)⟩, ⟨358, true, (119113/1000000)⟩, ⟨38, true, (5299/50000)⟩, ⟨67, true, (85399/500000)⟩, ⟨27, true, (114959/500000)⟩, ⟨346, true, (146397/1000000)⟩, ⟨69, true, (242889/1000000)⟩, ⟨16, true, (205841/1000000)⟩, ⟨36, true, (31647/250000)⟩, ⟨578, true, (49787/250000)⟩, ⟨357, true, (87209/500000)⟩, ⟨457, true, (28913/250000)⟩, ⟨389, true, (140747/1000000)⟩, ⟨138, true, (19603/125000)⟩, ⟨15, true, (83211/500000)⟩, ⟨569, true, (58911/200000)⟩, ⟨149, true, (153987/500000)⟩, ⟨349, true, (46469/125000)⟩, ⟨279, false, (446139/1000000)⟩, ⟨247, true, (336719/1000000)⟩, ⟨245, true, (392251/1000000)⟩, ⟨237, true, (348719/1000000)⟩, ⟨235, true, (215987/500000)⟩, ⟨89, true, (271481/500000)⟩, ⟨18, true, (18331/40000)⟩, ⟨48, true, (341123/1000000)⟩, ⟨13, true, (418283/1000000)⟩, ⟨249, true, (141681/200000)⟩, ⟨58, true, (778989/1000000)⟩, ⟨35, true, (361/500)⟩, ⟨678, true, (179139/1000000)⟩, ⟨367, true, (2443/20000)⟩, ⟨37, true, (218271/500000)⟩, ⟨167, true, (2144/15625)⟩, ⟨368, true, (19881/200000)⟩, ⟨236, true, (133569/1000000)⟩, ⟨357, false, (3263/10000)⟩, ⟨689, false, (204847/500000)⟩, ⟨478, true, (7557/50000)⟩, ⟨137, false, (444181/1000000)⟩, ⟨179, true, (60987/500000)⟩, ⟨689, true, (216941/1000000)⟩, ⟨568, true, (279909/1000000)⟩, ⟨17, true, (86823/500000)⟩, ⟨25, true, (82249/200000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨37, false, (59587/100000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 28, 30, 31, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 45, 46, 48, 49, 51, 54, 55, 57, 62, 63, 65, 67, 69, 71, 78, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 115, [19, 78, 74, 37, 89, 15, 44], ⟨59, true, (162763/1000000)⟩⟩, ⟨.polynomial 92, [20, 44, 30, 17, 34, 77, 53], ⟨47, true, (11543/62500)⟩⟩, ⟨.polynomial 93, [31, 77, 30, 78, 91, 45, 52], ⟨189, true, (32439/125000)⟩⟩, ⟨.polynomial 125, [96, 76, 43, 93, 16, 87, 44], ⟨26, true, (50327/500000)⟩⟩, ⟨.polynomial 121, [33, 76, 1, 94, 93, 18, 66], ⟨157, true, (97501/1000000)⟩⟩, ⟨.polynomial 39, [82, 53, 38, 81, 35, 0, 72], ⟨178, true, (176601/1000000)⟩⟩, ⟨.polynomial 94, [99, 53, 33, 94, 55, 45, 76], ⟨268, true, (123739/1000000)⟩⟩, ⟨.polynomial 42, [41, 52, 26, 85, 38, 79, 63], ⟨79, true, (41149/250000)⟩⟩]
def state80 : List Endpoint := [⟨79, true, (41149/250000)⟩, ⟨268, true, (123739/1000000)⟩, ⟨178, true, (176601/1000000)⟩, ⟨157, true, (97501/1000000)⟩, ⟨26, true, (50327/500000)⟩, ⟨189, true, (32439/125000)⟩, ⟨47, true, (11543/62500)⟩, ⟨59, true, (162763/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 43, [17, 98, 92], ⟨25, true, (207959/500000)⟩⟩, ⟨.polynomial 44, [22, 100, 19], ⟨34, true, (73197/200000)⟩⟩, ⟨.polynomial 46, [23, 22, 89], ⟨13, true, (425429/1000000)⟩⟩, ⟨.polynomial 48, [9, 101, 27], ⟨45, true, (19667/50000)⟩⟩, ⟨.polynomial 96, [10, 4, 87], ⟨49, true, (110571/250000)⟩⟩, ⟨.polynomial 50, [103, 21, 86], ⟨56, true, (178399/500000)⟩⟩, ⟨.polynomial 122, [0, 77, 102], ⟨568, false, (53101/125000)⟩⟩, ⟨.polynomial 51, [27, 103, 19], ⟨18, true, (46569/100000)⟩⟩]
def state81 : List Endpoint := [⟨18, true, (46569/100000)⟩, ⟨568, false, (53101/125000)⟩, ⟨56, true, (178399/500000)⟩, ⟨49, true, (110571/250000)⟩, ⟨45, true, (19667/50000)⟩, ⟨13, true, (425429/1000000)⟩, ⟨34, true, (73197/200000)⟩, ⟨25, true, (207959/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 126, [24, 104, 51], ⟨78, true, (442937/1000000)⟩⟩, ⟨.polynomial 97, [105, 28, 63], ⟨89, true, (55283/100000)⟩⟩, ⟨.polynomial 58, [33, 96, 90], ⟨359, true, (180209/500000)⟩⟩, ⟨.polynomial 99, [35, 95, 14], ⟨145, true, (306153/1000000)⟩⟩, ⟨.polynomial 59, [15, 93, 58], ⟨156, true, (327717/1000000)⟩⟩, ⟨.polynomial 60, [16, 35, 15], ⟨158, true, (1893/4000)⟩⟩, ⟨.polynomial 117, [31, 45], ⟨29, true, (8103/62500)⟩⟩, ⟨.polynomial 62, [12, 74], ⟨17, true, (44407/250000)⟩⟩]
def state82 : List Endpoint := [⟨17, true, (44407/250000)⟩, ⟨29, true, (8103/62500)⟩, ⟨158, true, (1893/4000)⟩, ⟨156, true, (327717/1000000)⟩, ⟨145, true, (306153/1000000)⟩, ⟨359, true, (180209/500000)⟩, ⟨89, true, (55283/100000)⟩, ⟨78, true, (442937/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 100, [44, 66], ⟨589, true, (17659/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [96, 109, 115, 34, 13, 50], ⟨457, true, (116099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [95, 105, 38, 39, 59, 32, 4], ⟨568, true, (7073/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [96, 106, 39, 40, 19, 105, 72], ⟨679, true, (108927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [97, 107, 40, 41, 10, 45, 25], ⟨689, true, (4461/20000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [80, 65, 37, 42, 59, 109, 72], ⟨468, true, (31243/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [94, 103, 38, 120, 64, 32], ⟨357, true, (34981/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [95, 104, 39, 121, 20, 87, 110], ⟨137, false, (442387/1000000)⟩⟩]
def state83 : List Endpoint := [⟨137, false, (442387/1000000)⟩, ⟨357, true, (34981/200000)⟩, ⟨468, true, (31243/200000)⟩, ⟨689, true, (4461/20000)⟩, ⟨679, true, (108927/1000000)⟩, ⟨568, true, (7073/25000)⟩, ⟨457, true, (116099/1000000)⟩, ⟨589, true, (17659/100000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [96, 105, 40, 122, 62, 109, 2], ⟨478, true, (151553/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [97, 106, 41, 123, 66, 6], ⟨578, true, (99857/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [97, 7, 122, 20, 53, 18], ⟨16, true, (8307/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [98, 8, 123, 21, 105, 41], ⟨356, false, (185873/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [99, 9, 124, 22, 104, 17, 53], ⟨369, false, (302367/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [100, 10, 125, 23, 126, 111, 34], ⟨169, true, (160929/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [101, 11, 126, 24, 100, 13], ⟨689, false, (406029/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [102, 5, 22, 129, 102], ⟨78, false, (145473/250000)⟩⟩]
def state84 : List Endpoint := [⟨78, false, (145473/250000)⟩, ⟨689, false, (406029/1000000)⟩, ⟨169, true, (160929/1000000)⟩, ⟨369, false, (302367/1000000)⟩, ⟨356, false, (185873/500000)⟩, ⟨16, true, (8307/40000)⟩, ⟨578, true, (99857/500000)⟩, ⟨478, true, (151553/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨78, false, (145473/250000)⟩, ⟨689, false, (406029/1000000)⟩, ⟨169, true, (160929/1000000)⟩, ⟨369, false, (302367/1000000)⟩, ⟨356, false, (185873/500000)⟩, ⟨16, true, (8307/40000)⟩, ⟨578, true, (99857/500000)⟩, ⟨478, true, (151553/1000000)⟩, ⟨137, false, (442387/1000000)⟩, ⟨357, true, (34981/200000)⟩, ⟨468, true, (31243/200000)⟩, ⟨689, true, (4461/20000)⟩, ⟨679, true, (108927/1000000)⟩, ⟨568, true, (7073/25000)⟩, ⟨457, true, (116099/1000000)⟩, ⟨17, true, (44407/250000)⟩, ⟨29, true, (8103/62500)⟩, ⟨156, true, (327717/1000000)⟩, ⟨145, true, (306153/1000000)⟩, ⟨78, true, (442937/1000000)⟩, ⟨18, true, (46569/100000)⟩, ⟨568, false, (53101/125000)⟩, ⟨56, true, (178399/500000)⟩, ⟨49, true, (110571/250000)⟩, ⟨13, true, (425429/1000000)⟩, ⟨34, true, (73197/200000)⟩, ⟨25, true, (207959/500000)⟩, ⟨268, true, (123739/1000000)⟩, ⟨157, true, (97501/1000000)⟩, ⟨26, true, (50327/500000)⟩, ⟨47, true, (11543/62500)⟩, ⟨59, true, (162763/1000000)⟩, ⟨137, true, (216047/1000000)⟩, ⟨369, true, (28929/200000)⟩, ⟨356, true, (51999/250000)⟩, ⟨126, true, (17539/125000)⟩, ⟨168, true, (166849/1000000)⟩, ⟨146, true, (26403/100000)⟩, ⟨358, true, (119113/1000000)⟩, ⟨38, true, (5299/50000)⟩, ⟨67, true, (85399/500000)⟩, ⟨346, true, (146397/1000000)⟩, ⟨69, true, (242889/1000000)⟩, ⟨36, true, (31647/250000)⟩, ⟨138, true, (19603/125000)⟩, ⟨149, true, (153987/500000)⟩, ⟨349, true, (46469/125000)⟩, ⟨247, true, (336719/1000000)⟩, ⟨245, true, (392251/1000000)⟩, ⟨237, true, (348719/1000000)⟩, ⟨48, true, (341123/1000000)⟩, ⟨249, true, (141681/200000)⟩, ⟨58, true, (778989/1000000)⟩, ⟨35, true, (361/500)⟩, ⟨678, true, (179139/1000000)⟩, ⟨179, true, (60987/500000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨37, false, (59587/100000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨128, false, (412920853623/500000000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨249, false, (437929/500000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 23, 24, 25, 26, 27, 29, 30, 31, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 53, 58, 61, 62, 64, 65, 66, 70, 72, 73, 74, 75, 85, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [69, 6, 19, 96, 76, 38], ⟨357, false, (8061/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 55, 95, 41, 100, 50, 94], ⟨236, true, (133869/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [69, 87, 37, 0, 50, 90, 20], ⟨456, true, (103493/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [70, 88, 38, 1, 54, 49, 48], ⟨469, true, (47403/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 41, 39, 96, 97, 90, 48], ⟨368, true, (99843/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [68, 41, 32, 40, 52, 87, 12], ⟨467, true, (38047/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [67, 84, 90, 15, 91, 23, 8], ⟨167, true, (34619/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [67, 35, 89, 21, 32, 60, 31], ⟨37, true, (110551/250000)⟩⟩]
def state85 : List Endpoint := [⟨37, true, (110551/250000)⟩, ⟨167, true, (34619/250000)⟩, ⟨467, true, (38047/250000)⟩, ⟨368, true, (99843/1000000)⟩, ⟨469, true, (47403/125000)⟩, ⟨456, true, (103493/500000)⟩, ⟨236, true, (133869/1000000)⟩, ⟨357, false, (8061/25000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [68, 36, 90, 22, 58, 60, 28], ⟨78, true, (223123/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [69, 37, 91, 23, 50, 43, 94], ⟨367, true, (12329/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [70, 38, 92, 24, 20, 23, 46], ⟨678, true, (90507/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [70, 4, 90, 39, 99, 98, 52], ⟨347, true, (46547/250000)⟩⟩, ⟨.polynomial 66, [2, 91], ⟨35, true, (36157/50000)⟩⟩, ⟨.polynomial 67, [92, 2], ⟨58, true, (12201/15625)⟩⟩, ⟨.polynomial 68, [103, 26], ⟨249, true, (708777/1000000)⟩⟩, ⟨.polynomial 70, [58, 20, 100], ⟨13, true, (427263/1000000)⟩⟩]
def state86 : List Endpoint := [⟨13, true, (427263/1000000)⟩, ⟨249, true, (708777/1000000)⟩, ⟨58, true, (12201/15625)⟩, ⟨35, true, (36157/50000)⟩, ⟨347, true, (46547/250000)⟩, ⟨678, true, (90507/500000)⟩, ⟨367, true, (12329/100000)⟩, ⟨78, true, (223123/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 71, [46, 112, 30], ⟨45, true, (393787/1000000)⟩⟩, ⟨.polynomial 72, [114, 111, 27], ⟨48, true, (68443/200000)⟩⟩, ⟨.polynomial 107, [87, 114, 9], ⟨578, false, (1048/3125)⟩⟩, ⟨.polynomial 74, [24, 113, 55], ⟨18, true, (116881/250000)⟩⟩, ⟨.polynomial 75, [114, 62, 31], ⟨89, true, (558939/1000000)⟩⟩, ⟨.polynomial 76, [19, 112, 55], ⟨235, true, (86973/200000)⟩⟩, ⟨.polynomial 77, [20, 111, 12], ⟨237, true, (350159/1000000)⟩⟩, ⟨.polynomial 3, [115, 114, 20], ⟨245, true, (196493/500000)⟩⟩]
def state87 : List Endpoint := [⟨245, true, (196493/500000)⟩, ⟨237, true, (350159/1000000)⟩, ⟨235, true, (86973/200000)⟩, ⟨89, true, (558939/1000000)⟩, ⟨18, true, (116881/250000)⟩, ⟨578, false, (1048/3125)⟩, ⟨48, true, (68443/200000)⟩, ⟨45, true, (393787/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 79, [116, 113, 18], ⟨247, true, (84547/250000)⟩⟩, ⟨.polynomial 108, [90, 0, 106], ⟨279, false, (44467/100000)⟩⟩, ⟨.polynomial 109, [115, 53, 15], ⟨278, true, (397753/1000000)⟩⟩, ⟨.polynomial 4, [15, 111, 108], ⟨349, true, (93047/250000)⟩⟩, ⟨.polynomial 123, [37, 60, 56], ⟨135, true, (488453/1000000)⟩⟩, ⟨.polynomial 101, [38, 113, 107], ⟨359, true, (72181/200000)⟩⟩, ⟨.polynomial 83, [58, 109, 23], ⟨156, true, (328977/1000000)⟩⟩, ⟨.polynomial 84, [110, 109, 43], ⟨569, true, (294927/1000000)⟩⟩]
def state88 : List Endpoint := [⟨569, true, (294927/1000000)⟩, ⟨156, true, (328977/1000000)⟩, ⟨359, true, (72181/200000)⟩, ⟨135, true, (488453/1000000)⟩, ⟨349, true, (93047/250000)⟩, ⟨278, true, (397753/1000000)⟩, ⟨279, false, (44467/100000)⟩, ⟨247, true, (84547/250000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨569, true, (294927/1000000)⟩, ⟨156, true, (328977/1000000)⟩, ⟨359, true, (72181/200000)⟩, ⟨135, true, (488453/1000000)⟩, ⟨349, true, (93047/250000)⟩, ⟨278, true, (397753/1000000)⟩, ⟨279, false, (44467/100000)⟩, ⟨245, true, (196493/500000)⟩, ⟨237, true, (350159/1000000)⟩, ⟨235, true, (86973/200000)⟩, ⟨89, true, (558939/1000000)⟩, ⟨18, true, (116881/250000)⟩, ⟨578, false, (1048/3125)⟩, ⟨48, true, (68443/200000)⟩, ⟨45, true, (393787/1000000)⟩, ⟨13, true, (427263/1000000)⟩, ⟨249, true, (708777/1000000)⟩, ⟨58, true, (12201/15625)⟩, ⟨35, true, (36157/50000)⟩, ⟨347, true, (46547/250000)⟩, ⟨678, true, (90507/500000)⟩, ⟨367, true, (12329/100000)⟩, ⟨78, true, (223123/500000)⟩, ⟨37, true, (110551/250000)⟩, ⟨167, true, (34619/250000)⟩, ⟨368, true, (99843/1000000)⟩, ⟨469, true, (47403/125000)⟩, ⟨236, true, (133869/1000000)⟩, ⟨357, false, (8061/25000)⟩, ⟨78, false, (145473/250000)⟩, ⟨689, false, (406029/1000000)⟩, ⟨369, false, (302367/1000000)⟩, ⟨356, false, (185873/500000)⟩, ⟨478, true, (151553/1000000)⟩, ⟨137, false, (442387/1000000)⟩, ⟨468, true, (31243/200000)⟩, ⟨689, true, (4461/20000)⟩, ⟨568, true, (7073/25000)⟩, ⟨17, true, (44407/250000)⟩, ⟨29, true, (8103/62500)⟩, ⟨568, false, (53101/125000)⟩, ⟨56, true, (178399/500000)⟩, ⟨49, true, (110571/250000)⟩, ⟨25, true, (207959/500000)⟩, ⟨26, true, (50327/500000)⟩, ⟨59, true, (162763/1000000)⟩, ⟨137, true, (216047/1000000)⟩, ⟨369, true, (28929/200000)⟩, ⟨356, true, (51999/250000)⟩, ⟨168, true, (166849/1000000)⟩, ⟨358, true, (119113/1000000)⟩, ⟨38, true, (5299/50000)⟩, ⟨149, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨37, false, (59587/100000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 33, 35, 36, 39, 40, 42, 43, 45, 47, 48, 53, 54, 55, 58, 61, 63, 64, 65, 66, 68, 70, 71, 77, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 85, [95, 17, 43, 51, 72], ⟨28, true, (134849/1000000)⟩⟩, ⟨.polynomial 102, [18, 92, 46, 12, 65], ⟨15, true, (85019/500000)⟩⟩, ⟨.polynomial 87, [5, 27, 52, 83, 34], ⟨138, true, (80493/500000)⟩⟩, ⟨.polynomial 103, [53, 50, 5, 28, 35], ⟨389, true, (143277/1000000)⟩⟩, ⟨.polynomial 88, [18, 90, 96, 11, 77], ⟨457, true, (58137/500000)⟩⟩, ⟨.polynomial 16, [23, 80, 97, 53, 71], ⟨357, true, (2189/12500)⟩⟩, ⟨.polynomial 18, [98, 43, 23, 81, 72], ⟨578, true, (200067/1000000)⟩⟩, ⟨.polynomial 118, [48, 32, 97, 55, 47], ⟨36, true, (129393/1000000)⟩⟩]
def state89 : List Endpoint := [⟨36, true, (129393/1000000)⟩, ⟨578, true, (200067/1000000)⟩, ⟨357, true, (2189/12500)⟩, ⟨457, true, (58137/500000)⟩, ⟨389, true, (143277/1000000)⟩, ⟨138, true, (80493/500000)⟩, ⟨15, true, (85019/500000)⟩, ⟨28, true, (134849/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 89, [49, 57, 98, 9, 48], ⟨16, true, (212157/1000000)⟩⟩, ⟨.polynomial 110, [50, 45, 99, 9, 49], ⟨69, true, (125953/500000)⟩⟩, ⟨.polynomial 119, [35, 36, 57, 45, 40], ⟨346, true, (74451/500000)⟩⟩, ⟨.polynomial 111, [103, 16, 33, 97, 23], ⟨27, true, (58513/250000)⟩⟩, ⟨.polynomial 112, [104, 32, 34, 87, 24], ⟨67, true, (173947/1000000)⟩⟩, ⟨.polynomial 124, [12, 63, 30, 102, 74], ⟨38, true, (106383/1000000)⟩⟩, ⟨.polynomial 21, [0, 93, 31, 96, 82], ⟨358, true, (5971/50000)⟩⟩, ⟨.polynomial 22, [54, 67, 106, 31, 82], ⟨129, true, (63537/500000)⟩⟩]
def state90 : List Endpoint := [⟨129, true, (63537/500000)⟩, ⟨358, true, (5971/50000)⟩, ⟨38, true, (106383/1000000)⟩, ⟨67, true, (173947/1000000)⟩, ⟨27, true, (58513/250000)⟩, ⟨346, true, (74451/500000)⟩, ⟨69, true, (125953/500000)⟩, ⟨16, true, (212157/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 25, [99, 57, 97, 30, 5, 14, 88], ⟨146, true, (267437/1000000)⟩⟩, ⟨.polynomial 27, [98, 34, 42, 15, 14, 58, 89], ⟨168, true, (33981/200000)⟩⟩, ⟨.polynomial 114, [93, 4, 39, 35, 12, 108, 47], ⟨356, true, (105219/500000)⟩⟩, ⟨.polynomial 127, [34, 104, 65, 63, 57, 46, 74], ⟨126, true, (28617/200000)⟩⟩, ⟨.polynomial 106, [72, 12, 111, 9, 62, 101, 51], ⟨14, true, (2509/8000)⟩⟩, ⟨.polynomial 35, [73, 48, 5, 10, 37, 102, 83], ⟨369, true, (145351/1000000)⟩⟩, ⟨.polynomial 120, [1, 102, 74, 45, 113, 41, 89], ⟨137, true, (219309/1000000)⟩⟩, ⟨.polynomial 115, [21, 103, 99, 46, 114, 17, 57], ⟨59, true, (165521/1000000)⟩⟩]
def state91 : List Endpoint := [⟨59, true, (165521/1000000)⟩, ⟨137, true, (219309/1000000)⟩, ⟨369, true, (145351/1000000)⟩, ⟨14, true, (2509/8000)⟩, ⟨126, true, (28617/200000)⟩, ⟨356, true, (105219/500000)⟩, ⟨168, true, (33981/200000)⟩, ⟨146, true, (267437/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 92, [22, 57, 35, 19, 41, 102, 80], ⟨47, true, (93663/500000)⟩⟩, ⟨.polynomial 93, [36, 102, 35, 103, 116, 58, 79], ⟨189, true, (132643/500000)⟩⟩, ⟨.polynomial 125, [121, 101, 53, 118, 18, 112, 54], ⟨26, true, (20551/200000)⟩⟩, ⟨.polynomial 121, [38, 101, 1, 119, 118, 20, 91], ⟨157, true, (24799/250000)⟩⟩, ⟨.polynomial 39, [107, 66, 45, 106, 41, 0, 97], ⟨178, true, (35677/200000)⟩⟩, ⟨.polynomial 94, [124, 66, 38, 119, 72, 54, 101], ⟨268, true, (125121/1000000)⟩⟩, ⟨.polynomial 42, [48, 83, 28, 110, 45, 104, 90], ⟨79, true, (166111/1000000)⟩⟩, ⟨.polynomial 43, [19, 123, 117], ⟨25, true, (105013/250000)⟩⟩]
def state92 : List Endpoint := [⟨25, true, (105013/250000)⟩, ⟨79, true, (166111/1000000)⟩, ⟨268, true, (125121/1000000)⟩, ⟨178, true, (35677/200000)⟩, ⟨157, true, (24799/250000)⟩, ⟨26, true, (20551/200000)⟩, ⟨189, true, (132643/500000)⟩, ⟨47, true, (93663/500000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨25, true, (105013/250000)⟩, ⟨79, true, (166111/1000000)⟩, ⟨268, true, (125121/1000000)⟩, ⟨178, true, (35677/200000)⟩, ⟨157, true, (24799/250000)⟩, ⟨26, true, (20551/200000)⟩, ⟨189, true, (132643/500000)⟩, ⟨47, true, (93663/500000)⟩, ⟨59, true, (165521/1000000)⟩, ⟨137, true, (219309/1000000)⟩, ⟨369, true, (145351/1000000)⟩, ⟨126, true, (28617/200000)⟩, ⟨356, true, (105219/500000)⟩, ⟨168, true, (33981/200000)⟩, ⟨146, true, (267437/1000000)⟩, ⟨358, true, (5971/50000)⟩, ⟨38, true, (106383/1000000)⟩, ⟨67, true, (173947/1000000)⟩, ⟨27, true, (58513/250000)⟩, ⟨346, true, (74451/500000)⟩, ⟨69, true, (125953/500000)⟩, ⟨16, true, (212157/1000000)⟩, ⟨36, true, (129393/1000000)⟩, ⟨578, true, (200067/1000000)⟩, ⟨357, true, (2189/12500)⟩, ⟨457, true, (58137/500000)⟩, ⟨389, true, (143277/1000000)⟩, ⟨138, true, (80493/500000)⟩, ⟨15, true, (85019/500000)⟩, ⟨569, true, (294927/1000000)⟩, ⟨349, true, (93047/250000)⟩, ⟨279, false, (44467/100000)⟩, ⟨245, true, (196493/500000)⟩, ⟨237, true, (350159/1000000)⟩, ⟨48, true, (68443/200000)⟩, ⟨249, true, (708777/1000000)⟩, ⟨58, true, (12201/15625)⟩, ⟨35, true, (36157/50000)⟩, ⟨678, true, (90507/500000)⟩, ⟨367, true, (12329/100000)⟩, ⟨167, true, (34619/250000)⟩, ⟨689, false, (406029/1000000)⟩, ⟨478, true, (151553/1000000)⟩, ⟨689, true, (4461/20000)⟩, ⟨149, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨37, false, (59587/100000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨135, false, (216351/250000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 36, 38, 39, 40, 45, 48, 49, 50, 52, 53, 56, 62, 65, 68, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 44, [22, 85, 19], ⟨34, true, (74259/200000)⟩⟩, ⟨.polynomial 46, [23, 22, 74], ⟨13, true, (8691/20000)⟩⟩, ⟨.polynomial 48, [9, 86, 27], ⟨45, true, (1983/5000)⟩⟩, ⟨.polynomial 96, [10, 4, 72], ⟨49, true, (446437/1000000)⟩⟩, ⟨.polynomial 50, [88, 21, 71], ⟨56, true, (359947/1000000)⟩⟩, ⟨.polynomial 122, [0, 62, 87], ⟨568, false, (421659/1000000)⟩⟩, ⟨.polynomial 51, [27, 88, 19], ⟨18, true, (237531/500000)⟩⟩, ⟨.polynomial 126, [24, 89, 45], ⟨78, true, (447961/1000000)⟩⟩]
def state93 : List Endpoint := [⟨78, true, (447961/1000000)⟩, ⟨18, true, (237531/500000)⟩, ⟨568, false, (421659/1000000)⟩, ⟨56, true, (359947/1000000)⟩, ⟨49, true, (446437/1000000)⟩, ⟨45, true, (1983/5000)⟩, ⟨13, true, (8691/20000)⟩, ⟨34, true, (74259/200000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 97, [90, 28, 51], ⟨89, true, (141989/250000)⟩⟩, ⟨.polynomial 58, [33, 81, 75], ⟨359, true, (2257/6250)⟩⟩, ⟨.polynomial 99, [35, 80, 14], ⟨145, true, (30847/100000)⟩⟩, ⟨.polynomial 59, [15, 78, 51], ⟨156, true, (20667/62500)⟩⟩, ⟨.polynomial 60, [16, 35, 15], ⟨158, true, (29853/62500)⟩⟩, ⟨.polynomial 117, [31, 44], ⟨29, true, (33079/250000)⟩⟩, ⟨.polynomial 62, [12, 61], ⟨17, true, (45359/250000)⟩⟩, ⟨.polynomial 100, [44, 56], ⟨589, true, (17787/100000)⟩⟩]
def state94 : List Endpoint := [⟨589, true, (17787/100000)⟩, ⟨17, true, (45359/250000)⟩, ⟨29, true, (33079/250000)⟩, ⟨158, true, (29853/62500)⟩, ⟨156, true, (20667/62500)⟩, ⟨145, true, (30847/100000)⟩, ⟨359, true, (2257/6250)⟩, ⟨89, true, (141989/250000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 128, [5], ⟨134, false, (69153/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [82, 95, 101, 35, 14, 49], ⟨457, true, (11669/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [82, 30, 13, 40, 82], ⟨36, false, (295019/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [82, 92, 40, 41, 55, 34, 6], ⟨568, true, (285801/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [83, 93, 41, 42, 21, 92, 65], ⟨679, true, (10927/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [84, 94, 42, 43, 12, 47, 27], ⟨689, true, (57137/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [69, 61, 39, 44, 56, 96, 64], ⟨468, true, (157279/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [81, 90, 40, 107, 87, 4], ⟨37, false, (595373/1000000)⟩⟩]
def state95 : List Endpoint := [⟨37, false, (595373/1000000)⟩, ⟨468, true, (157279/1000000)⟩, ⟨689, true, (57137/250000)⟩, ⟨679, true, (10927/100000)⟩, ⟨568, true, (285801/1000000)⟩, ⟨36, false, (295019/1000000)⟩, ⟨457, true, (11669/100000)⟩, ⟨134, false, (69153/100000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [82, 91, 41, 108, 61, 36], ⟨357, true, (175579/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [83, 92, 42, 109, 23, 77, 98], ⟨137, false, (440671/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [84, 93, 43, 110, 60, 97, 3], ⟨478, true, (151959/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [85, 94, 44, 111, 63, 7], ⟨578, true, (200609/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [85, 8, 110, 23, 56, 21], ⟨16, true, (106797/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [86, 9, 111, 24, 93, 44], ⟨356, false, (14723/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [87, 10, 112, 25, 92, 20, 56], ⟨369, false, (297793/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [88, 11, 113, 26, 114, 99, 37], ⟨169, true, (2561/15625)⟩⟩]
def state96 : List Endpoint := [⟨169, true, (2561/15625)⟩, ⟨369, false, (297793/1000000)⟩, ⟨356, false, (14723/40000)⟩, ⟨16, true, (106797/500000)⟩, ⟨578, true, (200609/1000000)⟩, ⟨478, true, (151959/1000000)⟩, ⟨137, false, (440671/1000000)⟩, ⟨357, true, (175579/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [89, 12, 114, 27, 88, 16], ⟨689, false, (50343/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [90, 5, 25, 117, 90], ⟨78, false, (580997/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [91, 6, 26, 118, 98, 49], ⟨357, false, (79359/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 73, 117, 52, 122, 68, 116], ⟨236, true, (134163/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [91, 109, 47, 0, 68, 112, 25], ⟨456, true, (207649/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [92, 110, 48, 1, 72, 67, 81], ⟨469, true, (189823/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [92, 52, 49, 118, 119, 112, 65], ⟨368, true, (100289/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [90, 105, 111, 14, 112, 27, 7], ⟨167, true, (139613/1000000)⟩⟩]
def state97 : List Endpoint := [⟨167, true, (139613/1000000)⟩, ⟨368, true, (100289/1000000)⟩, ⟨469, true, (189823/500000)⟩, ⟨456, true, (207649/1000000)⟩, ⟨236, true, (134163/1000000)⟩, ⟨357, false, (79359/250000)⟩, ⟨78, false, (580997/1000000)⟩, ⟨689, false, (50343/125000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨167, true, (139613/1000000)⟩, ⟨368, true, (100289/1000000)⟩, ⟨469, true, (189823/500000)⟩, ⟨456, true, (207649/1000000)⟩, ⟨236, true, (134163/1000000)⟩, ⟨357, false, (79359/250000)⟩, ⟨78, false, (580997/1000000)⟩, ⟨689, false, (50343/125000)⟩, ⟨369, false, (297793/1000000)⟩, ⟨356, false, (14723/40000)⟩, ⟨16, true, (106797/500000)⟩, ⟨578, true, (200609/1000000)⟩, ⟨478, true, (151959/1000000)⟩, ⟨137, false, (440671/1000000)⟩, ⟨357, true, (175579/1000000)⟩, ⟨37, false, (595373/1000000)⟩, ⟨468, true, (157279/1000000)⟩, ⟨689, true, (57137/250000)⟩, ⟨679, true, (10927/100000)⟩, ⟨568, true, (285801/1000000)⟩, ⟨457, true, (11669/100000)⟩, ⟨134, false, (69153/100000)⟩, ⟨17, true, (45359/250000)⟩, ⟨29, true, (33079/250000)⟩, ⟨18, true, (237531/500000)⟩, ⟨568, false, (421659/1000000)⟩, ⟨56, true, (359947/1000000)⟩, ⟨49, true, (446437/1000000)⟩, ⟨13, true, (8691/20000)⟩, ⟨34, true, (74259/200000)⟩, ⟨25, true, (105013/250000)⟩, ⟨268, true, (125121/1000000)⟩, ⟨178, true, (35677/200000)⟩, ⟨157, true, (24799/250000)⟩, ⟨26, true, (20551/200000)⟩, ⟨47, true, (93663/500000)⟩, ⟨59, true, (165521/1000000)⟩, ⟨137, true, (219309/1000000)⟩, ⟨369, true, (145351/1000000)⟩, ⟨356, true, (105219/500000)⟩, ⟨168, true, (33981/200000)⟩, ⟨358, true, (5971/50000)⟩, ⟨38, true, (106383/1000000)⟩, ⟨67, true, (173947/1000000)⟩, ⟨346, true, (74451/500000)⟩, ⟨69, true, (125953/500000)⟩, ⟨36, true, (129393/1000000)⟩, ⟨48, true, (68443/200000)⟩, ⟨58, true, (12201/15625)⟩, ⟨35, true, (36157/50000)⟩, ⟨149, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨156, false, (127204028903/200000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 33, 34, 35, 36, 38, 39, 40, 42, 43, 44, 45, 47, 48, 49, 50, 52, 53, 55, 56, 57, 59, 60, 62, 74, 76, 77, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [55, 33, 74, 20, 29, 49, 28], ⟨37, true, (447689/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [56, 34, 75, 21, 48, 49, 25], ⟨78, true, (224729/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [57, 35, 76, 22, 46, 41, 79], ⟨367, true, (124369/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [58, 36, 77, 23, 19, 22, 43], ⟨678, true, (91427/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [58, 4, 75, 37, 84, 83, 48], ⟨347, true, (18661/100000)⟩⟩, ⟨.polynomial 66, [2, 76], ⟨35, true, (724219/1000000)⟩⟩, ⟨.polynomial 67, [77, 2], ⟨58, true, (48919/62500)⟩⟩, ⟨.polynomial 68, [88, 25], ⟨249, true, (2216/3125)⟩⟩]
def state98 : List Endpoint := [⟨249, true, (2216/3125)⟩, ⟨58, true, (48919/62500)⟩, ⟨35, true, (724219/1000000)⟩, ⟨347, true, (18661/100000)⟩, ⟨678, true, (91427/500000)⟩, ⟨367, true, (124369/1000000)⟩, ⟨78, true, (224729/500000)⟩, ⟨37, true, (447689/1000000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 70, [54, 18, 85], ⟨13, true, (435987/1000000)⟩⟩, ⟨.polynomial 71, [44, 97, 29], ⟨45, true, (49627/125000)⟩⟩, ⟨.polynomial 72, [99, 96, 26], ⟨48, true, (343279/1000000)⟩⟩, ⟨.polynomial 107, [72, 99, 9], ⟨578, false, (83037/250000)⟩⟩, ⟨.polynomial 74, [22, 98, 52], ⟨18, true, (476499/1000000)⟩⟩, ⟨.polynomial 129, [56, 99, 9], ⟨78, true, (449801/1000000)⟩⟩, ⟨.polynomial 75, [100, 59, 31], ⟨89, true, (286727/500000)⟩⟩, ⟨.polynomial 76, [19, 98, 54], ⟨235, true, (437601/1000000)⟩⟩]
def state99 : List Endpoint := [⟨235, true, (437601/1000000)⟩, ⟨89, true, (286727/500000)⟩, ⟨78, true, (449801/1000000)⟩, ⟨18, true, (476499/1000000)⟩, ⟨578, false, (83037/250000)⟩, ⟨48, true, (343279/1000000)⟩, ⟨45, true, (49627/125000)⟩, ⟨13, true, (435987/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 77, [20, 97, 13], ⟨237, true, (87883/250000)⟩⟩, ⟨.polynomial 3, [101, 100, 20], ⟨245, true, (393649/1000000)⟩⟩, ⟨.polynomial 109, [99, 49, 14], ⟨278, true, (16039/40000)⟩⟩, ⟨.polynomial 4, [14, 95, 92], ⟨349, true, (37261/100000)⟩⟩, ⟨.polynomial 123, [34, 57, 53], ⟨135, true, (123521/250000)⟩⟩, ⟨.polynomial 101, [35, 97, 91], ⟨359, true, (361579/1000000)⟩⟩, ⟨.polynomial 83, [55, 93, 22], ⟨156, true, (331809/1000000)⟩⟩, ⟨.polynomial 130, [56, 34, 55], ⟨158, true, (47819/100000)⟩⟩]
def state100 : List Endpoint := [⟨158, true, (47819/100000)⟩, ⟨156, true, (331809/1000000)⟩, ⟨359, true, (361579/1000000)⟩, ⟨135, true, (123521/250000)⟩, ⟨349, true, (37261/100000)⟩, ⟨278, true, (16039/40000)⟩, ⟨245, true, (393649/1000000)⟩, ⟨237, true, (87883/250000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 84, [95, 94, 42], ⟨569, true, (29527/100000)⟩⟩, ⟨.polynomial 85, [116, 18, 55, 67, 93], ⟨28, true, (135749/1000000)⟩⟩, ⟨.polynomial 102, [19, 113, 62, 13, 86], ⟨15, true, (86703/500000)⟩⟩, ⟨.polynomial 87, [6, 28, 68, 104, 36], ⟨138, true, (32959/200000)⟩⟩, ⟨.polynomial 103, [69, 66, 6, 29, 37], ⟨389, true, (145677/1000000)⟩⟩, ⟨.polynomial 88, [19, 111, 117, 11, 98], ⟨457, true, (116849/1000000)⟩⟩, ⟨.polynomial 16, [24, 101, 118, 69, 92], ⟨357, true, (87891/500000)⟩⟩, ⟨.polynomial 18, [119, 50, 24, 102, 93], ⟨578, true, (40191/200000)⟩⟩]
def state101 : List Endpoint := [⟨578, true, (40191/200000)⟩, ⟨357, true, (87891/500000)⟩, ⟨457, true, (116849/1000000)⟩, ⟨389, true, (145677/1000000)⟩, ⟨138, true, (32959/200000)⟩, ⟨15, true, (86703/500000)⟩, ⟨28, true, (135749/1000000)⟩, ⟨569, true, (29527/100000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 118, [58, 33, 118, 71, 57], ⟨36, true, (16503/125000)⟩⟩, ⟨.polynomial 89, [59, 73, 119, 10, 58], ⟨16, true, (218221/1000000)⟩⟩, ⟨.polynomial 110, [60, 51, 120, 9, 59], ⟨69, true, (130111/500000)⟩⟩, ⟨.polynomial 131, [39, 10, 118, 73, 44], ⟨269, true, (2887/20000)⟩⟩, ⟨.polynomial 119, [37, 38, 74, 52, 43], ⟨346, true, (151299/1000000)⟩⟩, ⟨.polynomial 111, [125, 18, 23, 119, 25], ⟨27, true, (238213/1000000)⟩⟩, ⟨.polynomial 112, [126, 34, 24, 109, 26], ⟨67, true, (8857/50000)⟩⟩, ⟨.polynomial 124, [13, 80, 32, 124, 96], ⟨38, true, (106767/1000000)⟩⟩]
def state102 : List Endpoint := [⟨38, true, (106767/1000000)⟩, ⟨67, true, (8857/50000)⟩, ⟨27, true, (238213/1000000)⟩, ⟨346, true, (151299/1000000)⟩, ⟨269, true, (2887/20000)⟩, ⟨69, true, (130111/500000)⟩, ⟨16, true, (218221/1000000)⟩, ⟨36, true, (16503/125000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def kept103 : List Endpoint := [⟨38, true, (106767/1000000)⟩, ⟨67, true, (8857/50000)⟩, ⟨27, true, (238213/1000000)⟩, ⟨346, true, (151299/1000000)⟩, ⟨269, true, (2887/20000)⟩, ⟨69, true, (130111/500000)⟩, ⟨16, true, (218221/1000000)⟩, ⟨36, true, (16503/125000)⟩, ⟨578, true, (40191/200000)⟩, ⟨357, true, (87891/500000)⟩, ⟨457, true, (116849/1000000)⟩, ⟨389, true, (145677/1000000)⟩, ⟨138, true, (32959/200000)⟩, ⟨15, true, (86703/500000)⟩, ⟨569, true, (29527/100000)⟩, ⟨158, true, (47819/100000)⟩, ⟨349, true, (37261/100000)⟩, ⟨245, true, (393649/1000000)⟩, ⟨237, true, (87883/250000)⟩, ⟨235, true, (437601/1000000)⟩, ⟨89, true, (286727/500000)⟩, ⟨18, true, (476499/1000000)⟩, ⟨48, true, (343279/1000000)⟩, ⟨45, true, (49627/125000)⟩, ⟨13, true, (435987/1000000)⟩, ⟨249, true, (2216/3125)⟩, ⟨58, true, (48919/62500)⟩, ⟨35, true, (724219/1000000)⟩, ⟨347, true, (18661/100000)⟩, ⟨678, true, (91427/500000)⟩, ⟨367, true, (124369/1000000)⟩, ⟨37, true, (447689/1000000)⟩, ⟨167, true, (139613/1000000)⟩, ⟨368, true, (100289/1000000)⟩, ⟨236, true, (134163/1000000)⟩, ⟨357, false, (79359/250000)⟩, ⟨78, false, (580997/1000000)⟩, ⟨689, false, (50343/125000)⟩, ⟨369, false, (297793/1000000)⟩, ⟨478, true, (151959/1000000)⟩, ⟨137, false, (440671/1000000)⟩, ⟨37, false, (595373/1000000)⟩, ⟨689, true, (57137/250000)⟩, ⟨568, true, (285801/1000000)⟩, ⟨134, false, (69153/100000)⟩, ⟨17, true, (45359/250000)⟩, ⟨29, true, (33079/250000)⟩, ⟨56, true, (359947/1000000)⟩, ⟨49, true, (446437/1000000)⟩, ⟨34, true, (74259/200000)⟩, ⟨25, true, (105013/250000)⟩, ⟨268, true, (125121/1000000)⟩, ⟨178, true, (35677/200000)⟩, ⟨26, true, (20551/200000)⟩, ⟨149, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨158, false, (101928118297/125000000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨49, false, (416465434353/500000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (118764789119/250000000000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked103 : references state102 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 20, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 44, 45, 46, 47, 48, 52, 53, 55, 57, 59, 61, 62, 63, 66, 67, 69, 70, 71, 72, 74, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept103 := by decide +kernel

def steps103 : List Step := [⟨.polynomial 21, [0, 78, 26, 81, 67], ⟨358, true, (119719/1000000)⟩⟩, ⟨.polynomial 132, [23, 16, 22, 79, 65], ⟨148, true, (47671/200000)⟩⟩, ⟨.polynomial 22, [48, 56, 92, 27, 68], ⟨129, true, (128099/1000000)⟩⟩, ⟨.polynomial 25, [85, 50, 83, 26, 6, 16, 74], ⟨146, true, (67643/250000)⟩⟩, ⟨.polynomial 27, [84, 30, 37, 17, 16, 51, 75], ⟨168, true, (172751/1000000)⟩⟩, ⟨.polynomial 114, [79, 5, 35, 31, 14, 94, 41], ⟨356, true, (106387/500000)⟩⟩, ⟨.polynomial 133, [51, 57, 58, 59, 27, 90, 42], ⟨126, true, (29379/200000)⟩⟩, ⟨.polynomial 106, [61, 14, 97, 10, 55, 87, 45], ⟨14, true, (323209/1000000)⟩⟩]
def state103 : List Endpoint := [⟨14, true, (323209/1000000)⟩, ⟨126, true, (29379/200000)⟩, ⟨356, true, (106387/500000)⟩, ⟨168, true, (172751/1000000)⟩, ⟨146, true, (67643/250000)⟩, ⟨129, true, (128099/1000000)⟩, ⟨148, true, (47671/200000)⟩, ⟨358, true, (119719/1000000)⟩] ++ kept103
theorem checked103 : replayWithCorners facts clauses kept103 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 35, [62, 42, 5, 11, 33, 88, 69], ⟨369, true, (73011/500000)⟩⟩, ⟨.polynomial 120, [1, 88, 63, 40, 99, 37, 75], ⟨137, true, (44491/200000)⟩⟩, ⟨.polynomial 115, [23, 89, 85, 41, 100, 19, 50], ⟨59, true, (84087/500000)⟩⟩, ⟨.polynomial 92, [24, 50, 32, 21, 37, 88, 68], ⟨47, true, (23733/125000)⟩⟩, ⟨.polynomial 93, [33, 88, 32, 89, 102, 51, 68], ⟨189, true, (270667/1000000)⟩⟩, ⟨.polynomial 125, [107, 87, 47, 104, 20, 98, 48], ⟨26, true, (105231/1000000)⟩⟩, ⟨.polynomial 121, [35, 87, 1, 105, 104, 22, 77], ⟨157, true, (100817/1000000)⟩⟩, ⟨.polynomial 39, [93, 60, 41, 92, 37, 0, 83], ⟨178, true, (90053/500000)⟩⟩]
def state104 : List Endpoint := [⟨178, true, (90053/500000)⟩, ⟨157, true, (100817/1000000)⟩, ⟨26, true, (105231/1000000)⟩, ⟨189, true, (270667/1000000)⟩, ⟨47, true, (23733/125000)⟩, ⟨59, true, (84087/500000)⟩, ⟨137, true, (44491/200000)⟩, ⟨369, true, (73011/500000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 94, [110, 59, 35, 105, 66, 49, 87], ⟨268, true, (63209/500000)⟩⟩, ⟨.polynomial 134, [66, 72, 9, 96, 41, 93, 61], ⟨79, true, (16759/100000)⟩⟩, ⟨.polynomial 43, [20, 109, 103], ⟨25, true, (424213/1000000)⟩⟩, ⟨.polynomial 44, [26, 111, 22], ⟨34, true, (376323/1000000)⟩⟩, ⟨.polynomial 46, [27, 26, 100], ⟨13, true, (88649/200000)⟩⟩, ⟨.polynomial 48, [9, 112, 31], ⟨45, true, (399713/1000000)⟩⟩, ⟨.polynomial 96, [10, 4, 98], ⟨49, true, (225227/500000)⟩⟩, ⟨.polynomial 50, [114, 24, 97], ⟨56, true, (18157/50000)⟩⟩]
def state105 : List Endpoint := [⟨56, true, (18157/50000)⟩, ⟨49, true, (225227/500000)⟩, ⟨45, true, (399713/1000000)⟩, ⟨13, true, (88649/200000)⟩, ⟨34, true, (376323/1000000)⟩, ⟨25, true, (424213/1000000)⟩, ⟨79, true, (16759/100000)⟩, ⟨268, true, (63209/500000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨56, true, (18157/50000)⟩, ⟨49, true, (225227/500000)⟩, ⟨45, true, (399713/1000000)⟩, ⟨13, true, (88649/200000)⟩, ⟨34, true, (376323/1000000)⟩, ⟨25, true, (424213/1000000)⟩, ⟨79, true, (16759/100000)⟩, ⟨268, true, (63209/500000)⟩, ⟨178, true, (90053/500000)⟩, ⟨157, true, (100817/1000000)⟩, ⟨26, true, (105231/1000000)⟩, ⟨189, true, (270667/1000000)⟩, ⟨47, true, (23733/125000)⟩, ⟨59, true, (84087/500000)⟩, ⟨137, true, (44491/200000)⟩, ⟨369, true, (73011/500000)⟩, ⟨126, true, (29379/200000)⟩, ⟨356, true, (106387/500000)⟩, ⟨168, true, (172751/1000000)⟩, ⟨146, true, (67643/250000)⟩, ⟨148, true, (47671/200000)⟩, ⟨358, true, (119719/1000000)⟩, ⟨38, true, (106767/1000000)⟩, ⟨67, true, (8857/50000)⟩, ⟨27, true, (238213/1000000)⟩, ⟨346, true, (151299/1000000)⟩, ⟨269, true, (2887/20000)⟩, ⟨69, true, (130111/500000)⟩, ⟨16, true, (218221/1000000)⟩, ⟨36, true, (16503/125000)⟩, ⟨578, true, (40191/200000)⟩, ⟨357, true, (87891/500000)⟩, ⟨457, true, (116849/1000000)⟩, ⟨389, true, (145677/1000000)⟩, ⟨138, true, (32959/200000)⟩, ⟨15, true, (86703/500000)⟩, ⟨569, true, (29527/100000)⟩, ⟨349, true, (37261/100000)⟩, ⟨245, true, (393649/1000000)⟩, ⟨237, true, (87883/250000)⟩, ⟨48, true, (343279/1000000)⟩, ⟨249, true, (2216/3125)⟩, ⟨58, true, (48919/62500)⟩, ⟨35, true, (724219/1000000)⟩, ⟨678, true, (91427/500000)⟩, ⟨167, true, (139613/1000000)⟩, ⟨689, false, (50343/125000)⟩, ⟨37, false, (595373/1000000)⟩, ⟨689, true, (57137/250000)⟩, ⟨149, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨123, false, (324132005371/500000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨56, false, (123623129091/250000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2049095667/2500000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (33649/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 46, 49, 50, 51, 53, 56, 61, 65, 66, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.polynomial 122, [0, 58, 81], ⟨568, false, (209233/500000)⟩⟩, ⟨.polynomial 51, [29, 82, 19], ⟨18, true, (120993/250000)⟩⟩, ⟨.polynomial 126, [25, 83, 46], ⟨78, true, (226497/500000)⟩⟩, ⟨.polynomial 97, [84, 30, 51], ⟨89, true, (58177/100000)⟩⟩, ⟨.polynomial 58, [35, 76, 70], ⟨359, true, (180891/500000)⟩⟩, ⟨.polynomial 99, [37, 75, 14], ⟨145, true, (155333/500000)⟩⟩, ⟨.polynomial 59, [15, 73, 51], ⟨156, true, (33343/100000)⟩⟩, ⟨.polynomial 60, [16, 37, 15], ⟨158, true, (240939/500000)⟩⟩]
def state106 : List Endpoint := [⟨158, true, (240939/500000)⟩, ⟨156, true, (33343/100000)⟩, ⟨145, true, (155333/500000)⟩, ⟨359, true, (180891/500000)⟩, ⟨89, true, (58177/100000)⟩, ⟨78, true, (226497/500000)⟩, ⟨18, true, (120993/250000)⟩, ⟨568, false, (209233/500000)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 62, [11, 55], ⟨17, true, (92641/500000)⟩⟩, ⟨.polynomial 100, [45, 55], ⟨589, true, (7161/40000)⟩⟩, ⟨.polynomial 128, [4], ⟨134, false, (344667/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [76, 88, 94, 35, 13, 49], ⟨457, true, (1832/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [76, 29, 12, 41, 76], ⟨36, false, (28949/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [76, 86, 41, 42, 15, 88, 7], ⟨456, true, (104241/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [77, 87, 42, 43, 54, 88, 34], ⟨468, true, (158503/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [78, 88, 43, 44, 57, 36, 7], ⟨568, true, (11543/40000)⟩⟩]
def state107 : List Endpoint := [⟨568, true, (11543/40000)⟩, ⟨468, true, (158503/1000000)⟩, ⟨456, true, (104241/500000)⟩, ⟨36, false, (28949/100000)⟩, ⟨457, true, (1832/15625)⟩, ⟨134, false, (344667/500000)⟩, ⟨589, true, (7161/40000)⟩, ⟨17, true, (92641/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [79, 89, 44, 45, 22, 88, 66], ⟨679, true, (137/1250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [80, 90, 45, 46, 13, 50, 28], ⟨689, true, (233687/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [77, 85, 41, 101, 82, 5], ⟨37, false, (297167/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [78, 86, 42, 102, 62, 36], ⟨357, true, (176221/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [79, 87, 43, 103, 60, 91, 5], ⟨478, true, (152389/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [80, 88, 44, 104, 63, 5], ⟨578, true, (201477/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [80, 6, 103, 22, 80], ⟨56, false, (493031/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [81, 7, 104, 23, 58, 21], ⟨16, true, (109693/500000)⟩⟩]
def state108 : List Endpoint := [⟨16, true, (109693/500000)⟩, ⟨56, false, (493031/1000000)⟩, ⟨578, true, (201477/1000000)⟩, ⟨478, true, (152389/1000000)⟩, ⟨357, true, (176221/1000000)⟩, ⟨37, false, (297167/500000)⟩, ⟨689, true, (233687/1000000)⟩, ⟨679, true, (137/1250)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [82, 8, 105, 24, 88, 45], ⟨356, false, (72871/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [83, 9, 106, 25, 87, 20, 58], ⟨369, false, (293211/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [84, 10, 107, 26, 108, 94, 37], ⟨169, true, (10423/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [85, 11, 108, 27, 84, 17], ⟨689, false, (99857/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [86, 6, 25, 111, 86], ⟨78, false, (580129/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [87, 7, 26, 112, 87], ⟨578, false, (82153/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 74, 111, 53, 116, 69, 110], ⟨236, true, (26889/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [87, 104, 47, 0, 72, 68, 80], ⟨469, true, (47521/125000)⟩⟩]
def state109 : List Endpoint := [⟨469, true, (47521/125000)⟩, ⟨236, true, (26889/200000)⟩, ⟨578, false, (82153/250000)⟩, ⟨78, false, (580129/1000000)⟩, ⟨689, false, (99857/250000)⟩, ⟨169, true, (10423/62500)⟩, ⟨369, false, (293211/1000000)⟩, ⟨356, false, (72871/200000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def kept110 : List Endpoint := [⟨469, true, (47521/125000)⟩, ⟨236, true, (26889/200000)⟩, ⟨578, false, (82153/250000)⟩, ⟨78, false, (580129/1000000)⟩, ⟨689, false, (99857/250000)⟩, ⟨169, true, (10423/62500)⟩, ⟨369, false, (293211/1000000)⟩, ⟨356, false, (72871/200000)⟩, ⟨16, true, (109693/500000)⟩, ⟨56, false, (493031/1000000)⟩, ⟨478, true, (152389/1000000)⟩, ⟨357, true, (176221/1000000)⟩, ⟨37, false, (297167/500000)⟩, ⟨689, true, (233687/1000000)⟩, ⟨679, true, (137/1250)⟩, ⟨568, true, (11543/40000)⟩, ⟨468, true, (158503/1000000)⟩, ⟨456, true, (104241/500000)⟩, ⟨457, true, (1832/15625)⟩, ⟨134, false, (344667/500000)⟩, ⟨17, true, (92641/500000)⟩, ⟨156, true, (33343/100000)⟩, ⟨568, false, (209233/500000)⟩, ⟨56, true, (18157/50000)⟩, ⟨49, true, (225227/500000)⟩, ⟨13, true, (88649/200000)⟩, ⟨34, true, (376323/1000000)⟩, ⟨25, true, (424213/1000000)⟩, ⟨268, true, (63209/500000)⟩, ⟨157, true, (100817/1000000)⟩, ⟨26, true, (105231/1000000)⟩, ⟨47, true, (23733/125000)⟩, ⟨59, true, (84087/500000)⟩, ⟨137, true, (44491/200000)⟩, ⟨369, true, (73011/500000)⟩, ⟨126, true, (29379/200000)⟩, ⟨356, true, (106387/500000)⟩, ⟨168, true, (172751/1000000)⟩, ⟨146, true, (67643/250000)⟩, ⟨358, true, (119719/1000000)⟩, ⟨38, true, (106767/1000000)⟩, ⟨67, true, (8857/50000)⟩, ⟨346, true, (151299/1000000)⟩, ⟨269, true, (2887/20000)⟩, ⟨69, true, (130111/500000)⟩, ⟨36, true, (16503/125000)⟩, ⟨138, true, (32959/200000)⟩, ⟨35, true, (724219/1000000)⟩, ⟨149, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨145, false, (131235210881/250000000000)⟩, ⟨359, false, (370631/500000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨124, false, (27103654023/31250000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨25, false, (314642661/500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked110 : references state109 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 25, 31, 32, 33, 35, 36, 37, 39, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 57, 58, 59, 61, 66, 75, 81, 82, 83, 84, 85, 86, 87, 89, 90, 92, 93, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept110 := by decide +kernel

def steps110 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [54, 38, 35, 73, 74, 69, 46], ⟨368, true, (50349/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [53, 63, 68, 12, 69, 22, 6], ⟨167, true, (140701/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 31, 67, 20, 28, 49, 27], ⟨37, true, (56613/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [54, 32, 68, 21, 45, 39, 71], ⟨367, true, (15677/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [55, 33, 69, 22, 20, 19, 41], ⟨678, true, (184729/1000000)⟩⟩, ⟨.polynomial 66, [1, 68], ⟨35, true, (362633/500000)⟩⟩, ⟨.polynomial 67, [69, 1], ⟨58, true, (784579/1000000)⟩⟩, ⟨.polynomial 68, [77, 21], ⟨249, true, (14189/20000)⟩⟩]
def state110 : List Endpoint := [⟨249, true, (14189/20000)⟩, ⟨58, true, (784579/1000000)⟩, ⟨35, true, (362633/500000)⟩, ⟨678, true, (184729/1000000)⟩, ⟨367, true, (15677/125000)⟩, ⟨37, true, (56613/125000)⟩, ⟨167, true, (140701/1000000)⟩, ⟨368, true, (50349/500000)⟩] ++ kept110
theorem checked110 : replayWithCorners facts clauses kept110 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 70, [53, 16, 76], ⟨13, true, (44441/100000)⟩⟩, ⟨.polynomial 71, [40, 86, 27], ⟨45, true, (25007/62500)⟩⟩, ⟨.polynomial 72, [88, 85, 26], ⟨48, true, (344503/1000000)⟩⟩, ⟨.polynomial 74, [19, 86, 48], ⟨18, true, (485137/1000000)⟩⟩, ⟨.polynomial 129, [53, 87, 7], ⟨78, true, (454869/1000000)⟩⟩, ⟨.polynomial 129, [16, 88, 8], ⟨67, false, (189/625)⟩⟩, ⟨.polynomial 75, [89, 58, 27], ⟨89, true, (586909/1000000)⟩⟩, ⟨.polynomial 77, [16, 85, 11], ⟨237, true, (352861/1000000)⟩⟩]
def state111 : List Endpoint := [⟨237, true, (352861/1000000)⟩, ⟨89, true, (586909/1000000)⟩, ⟨67, false, (189/625)⟩, ⟨78, true, (454869/1000000)⟩, ⟨18, true, (485137/1000000)⟩, ⟨48, true, (344503/1000000)⟩, ⟨45, true, (25007/62500)⟩, ⟨13, true, (44441/100000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 78, [17, 59, 50], ⟨239, true, (424817/1000000)⟩⟩, ⟨.polynomial 3, [90, 89, 34], ⟨245, true, (197241/500000)⟩⟩, ⟨.polynomial 109, [88, 46, 13], ⟨278, true, (404147/1000000)⟩⟩, ⟨.polynomial 123, [30, 52, 48], ⟨135, true, (499493/1000000)⟩⟩, ⟨.polynomial 83, [49, 83, 18], ⟨156, true, (167259/500000)⟩⟩, ⟨.polynomial 84, [84, 83, 35], ⟨569, true, (739/2500)⟩⟩, ⟨.polynomial 85, [102, 15, 49, 62, 82], ⟨28, true, (2733/20000)⟩⟩, ⟨.polynomial 102, [16, 99, 55, 11, 78], ⟨15, true, (22089/125000)⟩⟩]
def state112 : List Endpoint := [⟨15, true, (22089/125000)⟩, ⟨28, true, (2733/20000)⟩, ⟨569, true, (739/2500)⟩, ⟨156, true, (167259/500000)⟩, ⟨135, true, (499493/1000000)⟩, ⟨278, true, (404147/1000000)⟩, ⟨245, true, (197241/500000)⟩, ⟨239, true, (424817/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 87, [4, 23, 63, 92, 31], ⟨138, true, (42151/250000)⟩⟩, ⟨.polynomial 88, [15, 96, 102, 7, 86], ⟨457, true, (11743/100000)⟩⟩, ⟨.polynomial 18, [103, 41, 19, 89, 35], ⟨578, true, (50607/250000)⟩⟩, ⟨.polynomial 118, [50, 26, 102, 63, 49], ⟨36, true, (134671/1000000)⟩⟩, ⟨.polynomial 89, [51, 65, 103, 7, 50], ⟨16, true, (112127/500000)⟩⟩, ⟨.polynomial 131, [30, 7, 101, 63, 36], ⟨269, true, (73173/500000)⟩⟩, ⟨.polynomial 119, [29, 30, 64, 46, 34], ⟨346, true, (153787/1000000)⟩⟩, ⟨.polynomial 111, [108, 12, 18, 102, 33], ⟨27, true, (60777/250000)⟩⟩]
def state113 : List Endpoint := [⟨27, true, (60777/250000)⟩, ⟨346, true, (153787/1000000)⟩, ⟨269, true, (73173/500000)⟩, ⟨16, true, (112127/500000)⟩, ⟨36, true, (134671/1000000)⟩, ⟨578, true, (50607/250000)⟩, ⟨457, true, (11743/100000)⟩, ⟨138, true, (42151/250000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def kept114 : List Endpoint := [⟨27, true, (60777/250000)⟩, ⟨346, true, (153787/1000000)⟩, ⟨269, true, (73173/500000)⟩, ⟨16, true, (112127/500000)⟩, ⟨36, true, (134671/1000000)⟩, ⟨578, true, (50607/250000)⟩, ⟨457, true, (11743/100000)⟩, ⟨138, true, (42151/250000)⟩, ⟨15, true, (22089/125000)⟩, ⟨28, true, (2733/20000)⟩, ⟨569, true, (739/2500)⟩, ⟨239, true, (424817/1000000)⟩, ⟨237, true, (352861/1000000)⟩, ⟨89, true, (586909/1000000)⟩, ⟨67, false, (189/625)⟩, ⟨78, true, (454869/1000000)⟩, ⟨18, true, (485137/1000000)⟩, ⟨48, true, (344503/1000000)⟩, ⟨13, true, (44441/100000)⟩, ⟨249, true, (14189/20000)⟩, ⟨58, true, (784579/1000000)⟩, ⟨35, true, (362633/500000)⟩, ⟨678, true, (184729/1000000)⟩, ⟨367, true, (15677/125000)⟩, ⟨37, true, (56613/125000)⟩, ⟨368, true, (50349/500000)⟩, ⟨236, true, (26889/200000)⟩, ⟨578, false, (82153/250000)⟩, ⟨78, false, (580129/1000000)⟩, ⟨369, false, (293211/1000000)⟩, ⟨56, false, (493031/1000000)⟩, ⟨478, true, (152389/1000000)⟩, ⟨37, false, (297167/500000)⟩, ⟨134, false, (344667/500000)⟩, ⟨17, true, (92641/500000)⟩, ⟨56, true, (18157/50000)⟩, ⟨49, true, (225227/500000)⟩, ⟨34, true, (376323/1000000)⟩, ⟨25, true, (424213/1000000)⟩, ⟨26, true, (105231/1000000)⟩, ⟨59, true, (84087/500000)⟩, ⟨137, true, (44491/200000)⟩, ⟨358, true, (119719/1000000)⟩, ⟨149, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨47, false, (412971/1000000)⟩, ⟨258, false, (83361088049/100000000000)⟩, ⟨89, false, (218650750669/250000000000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨48, false, (138191/200000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked114 : references state113 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 35, 38, 41, 42, 44, 51, 52, 55, 56, 58, 59, 62, 64, 65, 71, 80, 81, 82, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 111, 112] = some kept114 := by decide +kernel

def steps114 : List Step := [⟨.polynomial 135, [24, 54, 67, 23, 14], ⟨357, true, (2779/15625)⟩⟩, ⟨.polynomial 112, [68, 23, 16, 55, 28], ⟨67, true, (181011/1000000)⟩⟩, ⟨.polynomial 124, [11, 44, 22, 66, 48], ⟨38, true, (53577/500000)⟩⟩, ⟨.polynomial 21, [0, 60, 23, 63, 52], ⟨358, true, (120023/1000000)⟩⟩, ⟨.polynomial 136, [16, 44, 62, 42, 15, 71, 56], ⟨279, true, (159811/1000000)⟩⟩, ⟨.polynomial 27, [64, 25, 30, 13, 12, 40, 57], ⟨168, true, (281/1600)⟩⟩, ⟨.polynomial 114, [60, 3, 29, 26, 5, 71, 34], ⟨356, true, (43061/200000)⟩⟩, ⟨.polynomial 127, [25, 68, 48, 46, 41, 33, 39], ⟨126, true, (3771/25000)⟩⟩]
def state114 : List Endpoint := [⟨126, true, (3771/25000)⟩, ⟨356, true, (43061/200000)⟩, ⟨168, true, (281/1600)⟩, ⟨279, true, (159811/1000000)⟩, ⟨358, true, (120023/1000000)⟩, ⟨38, true, (53577/500000)⟩, ⟨67, true, (181011/1000000)⟩, ⟨357, true, (2779/15625)⟩] ++ kept114
theorem checked114 : replayWithCorners facts clauses kept114 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 106, [51, 12, 74, 9, 44, 67, 37], ⟨14, true, (333103/1000000)⟩⟩, ⟨.polynomial 93, [25, 64, 22, 65, 75, 40, 54], ⟨189, true, (275739/1000000)⟩⟩, ⟨.polynomial 121, [26, 63, 0, 77, 76, 15, 57], ⟨157, true, (102431/1000000)⟩⟩, ⟨.polynomial 39, [68, 45, 31, 67, 28, 0, 61], ⟨178, true, (90931/500000)⟩⟩, ⟨.polynomial 134, [49, 56, 3, 70, 30, 67, 45], ⟨79, true, (42871/250000)⟩⟩, ⟨.polynomial 43, [13, 80, 75], ⟨25, true, (107277/250000)⟩⟩, ⟨.polynomial 46, [18, 17, 73], ⟨13, true, (18077/40000)⟩⟩, ⟨.polynomial 50, [82, 13, 69], ⟨56, true, (367011/1000000)⟩⟩]
def state115 : List Endpoint := [⟨56, true, (367011/1000000)⟩, ⟨13, true, (18077/40000)⟩, ⟨25, true, (107277/250000)⟩, ⟨79, true, (42871/250000)⟩, ⟨178, true, (90931/500000)⟩, ⟨157, true, (102431/1000000)⟩, ⟨189, true, (275739/1000000)⟩, ⟨14, true, (333103/1000000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def kept116 : List Endpoint := [⟨56, true, (367011/1000000)⟩, ⟨13, true, (18077/40000)⟩, ⟨25, true, (107277/250000)⟩, ⟨79, true, (42871/250000)⟩, ⟨178, true, (90931/500000)⟩, ⟨157, true, (102431/1000000)⟩, ⟨126, true, (3771/25000)⟩, ⟨356, true, (43061/200000)⟩, ⟨168, true, (281/1600)⟩, ⟨279, true, (159811/1000000)⟩, ⟨358, true, (120023/1000000)⟩, ⟨67, true, (181011/1000000)⟩, ⟨357, true, (2779/15625)⟩, ⟨269, true, (73173/500000)⟩, ⟨16, true, (112127/500000)⟩, ⟨36, true, (134671/1000000)⟩, ⟨578, true, (50607/250000)⟩, ⟨457, true, (11743/100000)⟩, ⟨15, true, (22089/125000)⟩, ⟨569, true, (739/2500)⟩, ⟨237, true, (352861/1000000)⟩, ⟨48, true, (344503/1000000)⟩, ⟨249, true, (14189/20000)⟩, ⟨58, true, (784579/1000000)⟩, ⟨35, true, (362633/500000)⟩, ⟨678, true, (184729/1000000)⟩, ⟨236, true, (26889/200000)⟩, ⟨56, false, (493031/1000000)⟩, ⟨149, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨58, false, (109325649053/125000000000)⟩, ⟨13, false, (162077404491/250000000000)⟩, ⟨35, false, (216351/250000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked116 : references state115 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 14, 15, 18, 19, 20, 21, 22, 24, 26, 28, 33, 35, 36, 37, 38, 42, 46, 59, 60, 64, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept116 := by decide +kernel

def steps116 : List Step := [⟨.polynomial 51, [14, 43, 8], ⟨18, true, (492879/1000000)⟩⟩, ⟨.polynomial 126, [12, 44, 26], ⟨78, true, (22937/50000)⟩⟩, ⟨.polynomial 52, [28, 43, 9], ⟨235, true, (1771/4000)⟩⟩, ⟨.polynomial 53, [29, 9, 40], ⟨123, true, (75657/200000)⟩⟩, ⟨.polynomial 57, [44, 13, 37], ⟨259, true, (345811/1000000)⟩⟩, ⟨.polynomial 99, [22, 40, 10], ⟨145, true, (312861/1000000)⟩⟩, ⟨.polynomial 60, [11, 22, 10], ⟨158, true, (486721/1000000)⟩⟩, ⟨.polynomial 128, [1], ⟨134, false, (687139/1000000)⟩⟩]
def state116 : List Endpoint := [⟨134, false, (687139/1000000)⟩, ⟨158, true, (486721/1000000)⟩, ⟨145, true, (312861/1000000)⟩, ⟨259, true, (345811/1000000)⟩, ⟨123, true, (75657/200000)⟩, ⟨235, true, (1771/4000)⟩, ⟨78, true, (22937/50000)⟩, ⟨18, true, (492879/1000000)⟩] ++ kept116
theorem checked116 : replayWithCorners facts clauses kept116 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [39, 45, 22, 23, 31, 18, 1], ⟨568, true, (145763/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [40, 46, 23, 24, 12, 45, 38], ⟨679, true, (110277/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [37, 44, 21, 55, 33, 1], ⟨578, true, (25373/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [41, 2, 54, 11, 29, 10], ⟨16, true, (225617/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [42, 3, 55, 12, 44, 22], ⟨356, false, (89967/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [43, 2, 11, 58, 43], ⟨78, false, (289311/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 39, 57, 25, 61, 34, 56], ⟨236, true, (67383/500000)⟩⟩]
def state117 : List Endpoint := [⟨236, true, (67383/500000)⟩, ⟨78, false, (289311/500000)⟩, ⟨356, false, (89967/250000)⟩, ⟨16, true, (225617/1000000)⟩, ⟨578, true, (25373/125000)⟩, ⟨679, true, (110277/1000000)⟩, ⟨568, true, (145763/500000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-362633/500000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-18077/40000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-344503/1000000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-784579/1000000),[])]
def factor6 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2]), (-1,[1]), ((-1771/4000),[])]
def factor9 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-14189/20000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-345811/1000000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((687139/1000000),[])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-153987/500000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-739/2500),[])]
def factor15 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-225617/1000000),[])]
def factor16 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-2779/15625),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-110277/1000000),[])]
def factor20 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-367011/1000000),[])]
def factor22 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-107277/250000),[])]
def factor31 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation34
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (-1,[(0,6,7)]), (1,[(4,6,7)])]
end CoordinateRelation34
def factor34 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (1,[0, 6]), (-1,[0, 8]), (-1,[3, 6]), (-1,[9]), (1,[7]), (1,[3, 8])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (0,2,6,5) [7] false
end CoordinateRelation35
def factor35 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (-1,[4, 7]), (1,[0, 4]), (1,[6]), ((-449/1000),[])]
def factor36 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-75657/200000),[])]
def factor37 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-67383/500000),[])]
def factor38 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((89967/250000),[])]
def factor39 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-73173/500000),[])]
def factor40 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-352861/1000000),[])]
def factor41 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-60987/500000),[])]
def factor42 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-181011/1000000),[])]
def factor43 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state117, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (362633/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((362633/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (18077/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((18077/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (344503/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((344503/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (784579/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((784579/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (1771/4000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((1771/4000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (14189/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((14189/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (345811/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((345811/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, false, (687139/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((687139/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (739/2500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((739/2500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (225617/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((225617/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (2779/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((2779/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (110277/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((110277/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (367011/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((367011/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨25, true, (107277/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((107277/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation34.terms (by
      have hSpread := p.quad_spread (i := 5) (j := 0) (k := 1) (l := 4) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 5) (b := 0)
          (c := 2) (d := 4) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (5,2,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (5,2,7)) (sg := false) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := neg_le_abs (sarea (W 4) (W 6) (W 7)-sarea (W 0) (W 6) (W 7))
      norm_num [CoordinateRelation34.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,6,5) [7] false (by decide +kernel)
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
  · have he := hb (⟨123, true, (75657/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((75657/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (67383/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((67383/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, false, (89967/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((89967/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (73173/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((73173/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (352861/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((352861/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (60987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((60987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (181011/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((181011/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((18569/125000),(65637/250000)), ((14303/50000),(166347/500000)), ((102701/125000),(411723/500000)), ((264569/500000),(171401/250000)), ((550879/1000000),(346797/500000)), ((378939/500000),(760247/1000000)), ((428259/1000000),(429491/1000000)), ((12539/50000),(251917/1000000)), ((388981/1000000),(560327/1000000)), ((10353/15625),(81847/100000)), ((93739/100000),1), ((170691/1000000),(269939/1000000)), ((17001/125000),(274489/1000000)), ((11919/12500),1)]

def box0 : Box := [((125461/1000000),(352329/1000000)), ((15519/125000),(223777/500000)), ((617407/1000000),(216351/250000)), ((469897/1000000),(816349/1000000)), ((461057/1000000),(216351/250000)), ((647673/1000000),(874541/1000000)), ((290679/1000000),(543473/1000000)), ((218389/1000000),(422003/1000000)), ((287557/1000000),(27837/40000)), ((58569/100000),(220/251)), ((224267/250000),1), ((62697/500000),(235923/500000)), ((62071/500000),(250223/500000)), ((734857/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(125461/1000000)⟩, ⟨1,1,true,(15519/125000)⟩, ⟨2,2,true,(617407/1000000)⟩, ⟨3,0,false,(352329/1000000)⟩, ⟨3,5,true,(647673/1000000)⟩, ⟨4,3,true,(469897/1000000)⟩, ⟨4,11,false,(235923/500000)⟩, ⟨5,10,true,(224267/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpmpmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((125461/1000000),(352329/1000000)), ((15519/125000),(211327/500000)), ((617407/1000000),(865391/1000000)), ((469897/1000000),(816349/1000000)), ((469963/1000000),(216351/250000)), ((647673/1000000),(874541/1000000)), ((290679/1000000),(543473/1000000)), ((218389/1000000),(422003/1000000)), ((287557/1000000),(27837/40000)), ((58569/100000),(220/251)), ((224267/250000),1), ((125463/1000000),(160289/500000)), ((15519/125000),(119567/250000)), ((40337/50000),1)]
def cutGroup1 : List Cut := [⟨5,11,false,(160289/500000)⟩, ⟨6,12,true,(15519/125000)⟩, ⟨7,11,true,(125463/1000000)⟩, ⟨8,1,false,(211327/500000)⟩, ⟨9,12,false,(119567/250000)⟩, ⟨9,13,true,(40337/50000)⟩, ⟨10,4,true,(469963/1000000)⟩, ⟨11,2,false,(865391/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125461/1000000),(352329/1000000)), ((15519/125000),(211327/500000)), ((617407/1000000),(865391/1000000)), ((469897/1000000),(177899/250000)), ((494187/1000000),(216351/250000)), ((647673/1000000),(874541/1000000)), ((37649/125000),(271473/500000)), ((218389/1000000),(422003/1000000)), ((145357/500000),(687547/1000000)), ((58569/100000),(874537/1000000)), ((224267/250000),1), ((125463/1000000),(160289/500000)), ((15519/125000),(119567/250000)), ((435311/500000),1)]
def cutGroup2 : List Cut := [⟨12,3,false,(177899/250000)⟩, ⟨13,13,true,(435311/500000)⟩, ⟨14,4,true,(494187/1000000)⟩, ⟨15,6,true,(37649/125000)⟩, ⟨16,6,false,(271473/500000)⟩, ⟨17,9,false,(874537/1000000)⟩, ⟨18,8,false,(687547/1000000)⟩, ⟨19,8,true,(145357/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((125461/1000000),(352329/1000000)), ((15519/125000),(211327/500000)), ((617407/1000000),(841333/1000000)), ((469897/1000000),(177899/250000)), ((494187/1000000),(841333/1000000)), ((647673/1000000),(874541/1000000)), ((193847/500000),(271473/500000)), ((218461/1000000),(343631/1000000)), ((173321/500000),(687547/1000000)), ((618443/1000000),(874537/1000000)), ((224267/250000),1), ((125463/1000000),(160289/500000)), ((15519/125000),(119567/250000)), ((435311/500000),1)]
def cutGroup3 : List Cut := [⟨20,9,true,(618443/1000000)⟩, ⟨21,6,true,(193847/500000)⟩, ⟨21,7,false,(343631/1000000)⟩, ⟨22,8,true,(173321/500000)⟩, ⟨23,7,true,(218461/1000000)⟩, ⟨24,4,false,(865391/1000000)⟩, ⟨25,2,false,(841333/1000000)⟩, ⟨26,4,false,(841333/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((129801/1000000),(333173/1000000)), ((10243/50000),(211327/500000)), ((331063/500000),(841333/1000000)), ((469897/1000000),(177899/250000)), ((494187/1000000),(841333/1000000)), ((333477/500000),(435163/500000)), ((193847/500000),(271473/500000)), ((218461/1000000),(343631/1000000)), ((173321/500000),(687547/1000000)), ((618443/1000000),(874537/1000000)), ((224267/250000),1), ((125463/1000000),(160289/500000)), ((62427/500000),(119567/250000)), ((435311/500000),1)]
def cutGroup4 : List Cut := [⟨27,5,false,(435163/500000)⟩, ⟨28,12,true,(62427/500000)⟩, ⟨29,1,true,(62427/500000)⟩, ⟨0,0,true,(129801/1000000)⟩, ⟨30,1,true,(10243/50000)⟩, ⟨2,2,true,(331063/500000)⟩, ⟨3,0,false,(333173/1000000)⟩, ⟨3,5,true,(333477/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((129801/1000000),(333173/1000000)), ((10243/50000),(398583/1000000)), ((331063/500000),(417769/500000)), ((234983/500000),(177899/250000)), ((494187/1000000),(841333/1000000)), ((333477/500000),(435163/500000)), ((193847/500000),(271473/500000)), ((218461/1000000),(343631/1000000)), ((173321/500000),(687547/1000000)), ((618443/1000000),(874537/1000000)), ((448707/500000),1), ((146117/1000000),(18941/62500)), ((62793/500000),(387193/1000000)), ((435311/500000),1)]
def cutGroup5 : List Cut := [⟨4,3,true,(234983/500000)⟩, ⟨5,10,true,(448707/500000)⟩, ⟨5,11,false,(18941/62500)⟩, ⟨6,12,true,(62793/500000)⟩, ⟨7,11,true,(146117/1000000)⟩, ⟨8,1,false,(398583/1000000)⟩, ⟨9,12,false,(387193/1000000)⟩, ⟨11,2,false,(417769/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((129801/1000000),(333173/1000000)), ((10243/50000),(398583/1000000)), ((338581/500000),(417769/500000)), ((234983/500000),(4359/6250)), ((497983/1000000),(841333/1000000)), ((333477/500000),(208083/250000)), ((193847/500000),(252251/500000)), ((218461/1000000),(334821/1000000)), ((173321/500000),(687547/1000000)), ((618443/1000000),(435033/500000)), ((448707/500000),1), ((146117/1000000),(18941/62500)), ((62793/500000),(387193/1000000)), ((179731/200000),1)]
def cutGroup6 : List Cut := [⟨12,3,false,(4359/6250)⟩, ⟨13,5,false,(208083/250000)⟩, ⟨13,13,true,(179731/200000)⟩, ⟨14,4,true,(497983/1000000)⟩, ⟨16,2,true,(338581/500000)⟩, ⟨16,6,false,(252251/500000)⟩, ⟨16,7,false,(334821/1000000)⟩, ⟨17,9,false,(435033/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((129801/1000000),(65637/250000)), ((10243/50000),(77151/200000)), ((338581/500000),(417769/500000)), ((234983/500000),(4359/6250)), ((497983/1000000),(841333/1000000)), ((333477/500000),(208083/250000)), ((101413/250000),(252251/500000)), ((229419/1000000),(37101/125000)), ((360691/1000000),(26509/40000)), ((125881/200000),(435033/500000)), ((448707/500000),1), ((146117/1000000),(18941/62500)), ((62793/500000),(387193/1000000)), ((179731/200000),1)]
def cutGroup7 : List Cut := [⟨18,8,false,(26509/40000)⟩, ⟨20,9,true,(125881/200000)⟩, ⟨21,6,true,(101413/250000)⟩, ⟨21,7,false,(37101/125000)⟩, ⟨22,8,true,(360691/1000000)⟩, ⟨23,0,false,(65637/250000)⟩, ⟨23,7,true,(229419/1000000)⟩, ⟨31,1,false,(77151/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((7373/50000),(65637/250000)), ((10243/50000),(77151/200000)), ((338581/500000),(830903/1000000)), ((234983/500000),(4359/6250)), ((497983/1000000),(830903/1000000)), ((333477/500000),(208083/250000)), ((428259/1000000),(252251/500000)), ((229419/1000000),(37101/125000)), ((360691/1000000),(26509/40000)), ((125881/200000),(81847/100000)), ((448707/500000),1), ((7373/50000),(18941/62500)), ((135791/1000000),(387193/1000000)), ((179731/200000),1)]
def cutGroup8 : List Cut := [⟨24,4,false,(417769/500000)⟩, ⟨32,0,true,(7373/50000)⟩, ⟨33,11,true,(7373/50000)⟩, ⟨25,2,false,(830903/1000000)⟩, ⟨26,4,false,(830903/1000000)⟩, ⟨28,12,true,(135791/1000000)⟩, ⟨34,9,false,(81847/100000)⟩, ⟨35,6,true,(428259/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((18569/125000),(65637/250000)), ((14303/50000),(77151/200000)), ((687657/1000000),(830903/1000000)), ((491963/1000000),(4359/6250)), ((550879/1000000),(830903/1000000)), ((21639/31250),(208083/250000)), ((428259/1000000),(252251/500000)), ((229419/1000000),(37101/125000)), ((360691/1000000),(26509/40000)), ((125881/200000),(81847/100000)), ((460199/500000),1), ((7373/50000),(269939/1000000)), ((135791/1000000),(387193/1000000)), ((179731/200000),1)]
def cutGroup9 : List Cut := [⟨0,0,true,(18569/125000)⟩, ⟨30,1,true,(14303/50000)⟩, ⟨30,4,true,(550879/1000000)⟩, ⟨2,2,true,(687657/1000000)⟩, ⟨3,5,true,(21639/31250)⟩, ⟨4,3,true,(491963/1000000)⟩, ⟨5,10,true,(460199/500000)⟩, ⟨5,11,false,(269939/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((18569/125000),(65637/250000)), ((14303/50000),(75283/200000)), ((185137/250000),(411723/500000)), ((491963/1000000),(4359/6250)), ((550879/1000000),(830903/1000000)), ((6943/10000),(208083/250000)), ((428259/1000000),(252251/500000)), ((229419/1000000),(37101/125000)), ((360691/1000000),(26509/40000)), ((125881/200000),(81847/100000)), ((460199/500000),1), ((170691/1000000),(269939/1000000)), ((17001/125000),(295187/1000000)), ((179731/200000),1)]
def cutGroup10 : List Cut := [⟨6,12,true,(17001/125000)⟩, ⟨7,11,true,(170691/1000000)⟩, ⟨8,2,true,(72881/100000)⟩, ⟨36,1,false,(75283/200000)⟩, ⟨36,2,true,(185137/250000)⟩, ⟨36,5,true,(6943/10000)⟩, ⟨9,12,false,(295187/1000000)⟩, ⟨11,2,false,(411723/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((18569/125000),(65637/250000)), ((14303/50000),(73879/200000)), ((102701/125000),(411723/500000)), ((264569/500000),(171401/250000)), ((550879/1000000),(830903/1000000)), ((6943/10000),(760247/1000000)), ((428259/1000000),(252251/500000)), ((12539/50000),(37101/125000)), ((360691/1000000),(26509/40000)), ((125881/200000),(81847/100000)), ((93739/100000),1), ((170691/1000000),(269939/1000000)), ((17001/125000),(295187/1000000)), ((11919/12500),1)]
def cutGroup11 : List Cut := [⟨11,3,true,(264569/500000)⟩, ⟨11,10,true,(93739/100000)⟩, ⟨12,3,false,(171401/250000)⟩, ⟨13,5,false,(760247/1000000)⟩, ⟨13,13,true,(11919/12500)⟩, ⟨37,1,false,(73879/200000)⟩, ⟨37,7,true,(12539/50000)⟩, ⟨16,2,true,(102701/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((18569/125000),(65637/250000)), ((14303/50000),(166347/500000)), ((102701/125000),(411723/500000)), ((264569/500000),(171401/250000)), ((550879/1000000),(346797/500000)), ((378939/500000),(760247/1000000)), ((428259/1000000),(429491/1000000)), ((12539/50000),(251917/1000000)), ((388981/1000000),(26509/40000)), ((41039/62500),(81847/100000)), ((93739/100000),1), ((170691/1000000),(269939/1000000)), ((17001/125000),(274489/1000000)), ((11919/12500),1)]
def cutGroup12 : List Cut := [⟨16,5,true,(378939/500000)⟩, ⟨16,6,false,(429491/1000000)⟩, ⟨16,7,false,(251917/1000000)⟩, ⟨38,4,false,(346797/500000)⟩, ⟨39,1,false,(166347/500000)⟩, ⟨39,12,false,(274489/1000000)⟩, ⟨40,9,true,(41039/62500)⟩, ⟨41,8,true,(388981/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨18,8,false,(560327/1000000)⟩, ⟨42,9,true,(10353/15625)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state117, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state117, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor43.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor43 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS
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
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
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
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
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
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hkept103 := retain_endpoints hstate102 retainChecked103
  have hstate103 := replayWithCorners_sound hs hx hr hkept103 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hkept110 := retain_endpoints hstate109 retainChecked110
  have hstate110 := replayWithCorners_sound hs hx hr hkept110 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hkept114 := retain_endpoints hstate113 retainChecked114
  have hstate114 := replayWithCorners_sound hs hx hr hkept114 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hkept116 := retain_endpoints hstate115 retainChecked116
  have hstate116 := replayWithCorners_sound hs hx hr hkept116 checked116
  have hstate117 := replayWithCorners_sound hs hx hr hstate116 checked117
  exact coordinate_false p hbox hs hstate117


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmmmpmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmpmpmpm
