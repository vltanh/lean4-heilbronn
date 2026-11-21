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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmmpppmpm

/-! The scalar contradiction of the BC/FS route BoundsRmmmpppmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmmpppmpmp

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmmpppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-9508947799/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((1977859581/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((115375103147/5500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((4862627429/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-52634644417/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((47648712499/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-3710003759/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-50576080761/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((7435463413/275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (6,9,3) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨359, false, (74793/100000)⟩, ⟨358, false, (28657455653/55000000000)⟩, ⟨135, false, (27241/31250)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨345, false, (17363788789/31250000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨125, false, (41372267179/50000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (74793/100000)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨235, false, (74793/100000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨38, false, (6080315273/10742187500)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (3103322801/31250000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨345, true, (4009/31250)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (143289825163/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (288311971/1000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmmpppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (524368262389/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((524368262389/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (17549239049/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((17549239049/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,9) false (344249458663/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((344249458663/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (74793/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((74793/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (28657455653/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((28657455653/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (27241/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((27241/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (12844169369/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((12844169369/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (17363788789/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((17363788789/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (438109/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((438109/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (230591823687/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((230591823687/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (41372267179/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((41372267179/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (438109/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((438109/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (109396413583/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((109396413583/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (74793/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((74793/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (3274661919/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((3274661919/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (74793/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((74793/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (86592615943/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((86592615943/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (83850002469/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((83850002469/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (41447505313/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((41447505313/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (6080315273/10742187500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((6080315273/10742187500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (511667703/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((511667703/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (27241/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((27241/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (3219384021/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((3219384021/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (370901275469/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((370901275469/687500000000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (3103322801/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-3103322801/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (22194875893/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-22194875893/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (13700760951/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-13700760951/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (4009/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-4009/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (143289825163/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-143289825163/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (476941040889/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-476941040889/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (288311971/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-288311971/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 6 7 8 9
def clause : Clause := [[(1,[678, 149]), (-1,[789, 146]), (-1,[689, 147]), (-1,[679, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 8 9 2 3 4 7
def clause : Clause := [[(-1,[234, 789]), (1,[347, 289]), (-1,[247, 389]), (-1,[237, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def terms : SignedPoly := earSupportTerms (8,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(1,[35, 16]), (-1,[13, 56]), (-1,[36, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨0,3,1,8,9⟩
def clause : Clause := [[(-1,[13, 89]), (-1,[38, 19]), (1,[39, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 1 7 2 4 8 9
def clause : Clause := [[(-1,[248, 179]), (-1,[489, 127]), (-1,[289, 147]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def terms : SignedPoly := earSupportTerms (9,1,0,3,8) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C90

namespace C91
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 6 8 0 3 1 9
def clause : Clause := [[(-1,[13, 689]), (-1,[139, 68]), (-1,[19, 368]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.supportPent (0,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C100

namespace C101
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C104

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 8 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 9 1 0 3 8 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C100.terms (by
      have h := p.upper_area.2
      norm_num [C100.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    signed_clause hs C104.terms (by
      have h := p.upper_area.1
      norm_num [C104.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [24, 85, 81], ⟨356, false, (7808/15625)⟩⟩, ⟨.polynomial 1, [71, 66, 49], ⟨245, true, (142653/500000)⟩⟩, ⟨.polynomial 2, [89, 79, 88, 80, 23], ⟨15, true, (2729/25000)⟩⟩, ⟨.polynomial 3, [94, 62, 92, 65, 13], ⟨29, true, (21583/200000)⟩⟩, ⟨.polynomial 4, [77, 71, 76, 72, 13], ⟨234, true, (12909/125000)⟩⟩, ⟨.polynomial 5, [76, 70, 75, 71, 19], ⟨126, true, (102909/1000000)⟩⟩, ⟨.polynomial 6, [76, 69, 73, 71, 20], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [95, 60, 92, 64, 30], ⟨346, true, (20639/200000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (20639/200000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (102909/1000000)⟩, ⟨234, true, (12909/125000)⟩, ⟨29, true, (21583/200000)⟩, ⟨15, true, (2729/25000)⟩, ⟨245, true, (142653/500000)⟩, ⟨356, false, (7808/15625)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [95, 61, 93, 62, 31], ⟨356, true, (8079/50000)⟩⟩, ⟨.polynomial 9, [77, 54, 76, 55, 23], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 10, [67, 56, 66, 59, 18], ⟨148, true, (60039/500000)⟩⟩, ⟨.polynomial 11, [68, 52, 66, 55, 11], ⟨347, true, (127239/1000000)⟩⟩, ⟨.polynomial 12, [98, 55, 89, 69, 15], ⟨14, true, (172279/1000000)⟩⟩, ⟨.polynomial 13, [98, 53, 94, 66, 12], ⟨16, true, (103847/1000000)⟩⟩, ⟨.polynomial 14, [98, 60, 93, 70, 19], ⟨48, true, (24899/250000)⟩⟩, ⟨.polynomial 15, [88, 5, 74, 71, 17], ⟨248, true, (21567/200000)⟩⟩]
def state1 : List Endpoint := [⟨248, true, (21567/200000)⟩, ⟨48, true, (24899/250000)⟩, ⟨16, true, (103847/1000000)⟩, ⟨14, true, (172279/1000000)⟩, ⟨347, true, (127239/1000000)⟩, ⟨148, true, (60039/500000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (8079/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [12, 59, 93, 83, 35], ⟨129, true, (1411/12500)⟩⟩, ⟨.polynomial 17, [89, 46, 76, 68, 19], ⟨279, true, (131143/1000000)⟩⟩, ⟨.polynomial 18, [89, 98, 62, 110, 87, 15, 38], ⟨127, true, (73013/500000)⟩⟩, ⟨.polynomial 19, [76, 100, 72, 102, 11, 16, 43], ⟨146, true, (18301/100000)⟩⟩, ⟨.polynomial 20, [77, 100, 64, 107, 8, 17, 40], ⟨137, true, (4319/25000)⟩⟩, ⟨.polynomial 21, [64, 111, 4, 103, 88, 7, 34], ⟨69, true, (15499/125000)⟩⟩, ⟨.polynomial 22, [6, 0, 12, 112, 89, 98, 31], ⟨46, true, (100177/1000000)⟩⟩, ⟨.polynomial 23, [109, 88, 76, 115, 108, 89, 40], ⟨16, true, (105017/1000000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (105017/1000000)⟩, ⟨46, true, (100177/1000000)⟩, ⟨69, true, (15499/125000)⟩, ⟨137, true, (4319/25000)⟩, ⟨146, true, (18301/100000)⟩, ⟨127, true, (73013/500000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨129, true, (1411/12500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [68, 83, 66, 7, 13, 6, 36], ⟨178, true, (25903/250000)⟩⟩, ⟨.polynomial 25, [23, 78, 90, 82, 95, 79, 41], ⟨456, true, (82901/500000)⟩⟩, ⟨.polynomial 26, [96, 5, 87, 83, 95, 79, 42], ⟨467, true, (25281/200000)⟩⟩, ⟨.polynomial 27, [59, 102, 86, 80, 10, 79, 37], ⟨369, true, (24087/200000)⟩⟩, ⟨.polynomial 28, [120, 72, 92, 15, 108, 99, 29], ⟨27, true, (76859/500000)⟩⟩, ⟨.polynomial 29, [110, 73, 66, 16, 109, 9, 30], ⟨67, true, (105041/1000000)⟩⟩, ⟨.polynomial 30, [59, 87, 80, 74, 81, 19, 30], ⟨378, true, (18567/125000)⟩⟩, ⟨.polynomial 31, [60, 11, 61, 75, 62, 20, 31], ⟨678, true, (25809/250000)⟩⟩]
def state3 : List Endpoint := [⟨678, true, (25809/250000)⟩, ⟨378, true, (18567/125000)⟩, ⟨67, true, (105041/1000000)⟩, ⟨27, true, (76859/500000)⟩, ⟨369, true, (24087/200000)⟩, ⟨467, true, (25281/200000)⟩, ⟨456, true, (82901/500000)⟩, ⟨178, true, (25903/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [119, 76, 29, 20, 118, 79, 38], ⟨47, true, (119739/1000000)⟩⟩, ⟨.polynomial 33, [106, 67, 83, 27, 92, 86, 48], ⟨168, true, (68123/500000)⟩⟩, ⟨.polynomial 34, [105, 65, 77, 95, 17, 7, 46], ⟨167, true, (48259/500000)⟩⟩, ⟨.polynomial 35, [30, 64, 104, 85, 109, 25, 44], ⟨347, true, (133573/1000000)⟩⟩, ⟨.polynomial 36, [126, 13, 106], ⟨24, true, (286177/1000000)⟩⟩, ⟨.polynomial 37, [8, 117, 101], ⟨25, true, (169859/500000)⟩⟩, ⟨.polynomial 38, [123, 15, 30], ⟨34, true, (74093/250000)⟩⟩, ⟨.polynomial 39, [63, 124, 30], ⟨56, false, (154283/250000)⟩⟩]
def state4 : List Endpoint := [⟨56, false, (154283/250000)⟩, ⟨34, true, (74093/250000)⟩, ⟨25, true, (169859/500000)⟩, ⟨24, true, (286177/1000000)⟩, ⟨347, true, (133573/1000000)⟩, ⟨167, true, (48259/500000)⟩, ⟨168, true, (68123/500000)⟩, ⟨47, true, (119739/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨56, false, (154283/250000)⟩, ⟨34, true, (74093/250000)⟩, ⟨25, true, (169859/500000)⟩, ⟨24, true, (286177/1000000)⟩, ⟨347, true, (133573/1000000)⟩, ⟨167, true, (48259/500000)⟩, ⟨168, true, (68123/500000)⟩, ⟨47, true, (119739/1000000)⟩, ⟨678, true, (25809/250000)⟩, ⟨378, true, (18567/125000)⟩, ⟨67, true, (105041/1000000)⟩, ⟨27, true, (76859/500000)⟩, ⟨369, true, (24087/200000)⟩, ⟨467, true, (25281/200000)⟩, ⟨456, true, (82901/500000)⟩, ⟨178, true, (25903/250000)⟩, ⟨16, true, (105017/1000000)⟩, ⟨46, true, (100177/1000000)⟩, ⟨127, true, (73013/500000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨129, true, (1411/12500)⟩, ⟨248, true, (21567/200000)⟩, ⟨48, true, (24899/250000)⟩, ⟨148, true, (60039/500000)⟩, ⟨356, true, (8079/50000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (102909/1000000)⟩, ⟨15, true, (2729/25000)⟩, ⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨359, false, (74793/100000)⟩, ⟨358, false, (28657455653/55000000000)⟩, ⟨135, false, (27241/31250)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨345, false, (17363788789/31250000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨125, false, (41372267179/50000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (74793/100000)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨38, false, (6080315273/10742187500)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨345, true, (4009/31250)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 29, 31, 33, 34, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 73, 75, 76, 77, 78, 79, 81, 83, 84, 85, 86, 87, 89, 91, 93, 94, 96, 97, 98, 99, 100, 101, 104, 105, 107, 110, 111, 113, 115, 116, 117, 120, 125, 127, 129, 130, 131, 133] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [89, 16, 71], ⟨13, true, (291017/1000000)⟩⟩, ⟨.polynomial 41, [89, 11, 61], ⟨56, true, (291041/1000000)⟩⟩, ⟨.polynomial 42, [87, 82, 26], ⟨235, true, (17379/50000)⟩⟩, ⟨.polynomial 43, [88, 29, 74], ⟨123, true, (288909/1000000)⟩⟩, ⟨.polynomial 44, [89, 29, 16], ⟨239, true, (172289/500000)⟩⟩, ⟨.polynomial 45, [87, 85, 19], ⟨245, true, (175901/500000)⟩⟩, ⟨.polynomial 46, [88, 84, 19], ⟨247, true, (62481/200000)⟩⟩, ⟨.polynomial 47, [86, 26, 65], ⟨259, true, (317143/1000000)⟩⟩]
def state5 : List Endpoint := [⟨259, true, (317143/1000000)⟩, ⟨247, true, (62481/200000)⟩, ⟨245, true, (175901/500000)⟩, ⟨239, true, (172289/500000)⟩, ⟨123, true, (288909/1000000)⟩, ⟨235, true, (17379/50000)⟩, ⟨56, true, (291041/1000000)⟩, ⟨13, true, (291017/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [86, 85, 16], ⟨278, true, (72309/250000)⟩⟩, ⟨.polynomial 49, [13, 79, 72], ⟨349, true, (319573/1000000)⟩⟩, ⟨.polynomial 50, [19, 80, 66], ⟨389, true, (41817/125000)⟩⟩, ⟨.polynomial 51, [73, 71, 16], ⟨156, true, (141259/500000)⟩⟩, ⟨.polynomial 52, [27, 69, 68], ⟨189, true, (72403/250000)⟩⟩, ⟨.polynomial 53, [72, 13], ⟨59, true, (110691/1000000)⟩⟩, ⟨.polynomial 54, [11, 56], ⟨234, true, (113141/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [70, 97, 32, 107, 69, 62], ⟨56, false, (597/1000)⟩⟩]
def state6 : List Endpoint := [⟨56, false, (597/1000)⟩, ⟨234, true, (113141/1000000)⟩, ⟨59, true, (110691/1000000)⟩, ⟨189, true, (72403/250000)⟩, ⟨156, true, (141259/500000)⟩, ⟨389, true, (41817/125000)⟩, ⟨349, true, (319573/1000000)⟩, ⟨278, true, (72309/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [70, 95, 104, 27, 71, 58], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [71, 96, 105, 28, 107, 14], ⟨357, true, (70193/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [72, 97, 106, 29, 40, 39, 85], ⟨478, true, (5993/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [72, 96, 105, 111, 26, 12, 0], ⟨467, true, (137323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [71, 44, 18, 109, 19, 47], ⟨16, true, (13601/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [71, 92, 0, 110, 22, 95], ⟨346, true, (5217/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [69, 90, 110, 29, 109, 86, 83], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [67, 94, 49, 108, 17, 98, 92], ⟨456, true, (181427/1000000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (181427/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨346, true, (5217/50000)⟩, ⟨16, true, (13601/125000)⟩, ⟨467, true, (137323/1000000)⟩, ⟨478, true, (5993/62500)⟩, ⟨357, true, (70193/500000)⟩, ⟨247, false, (597/1000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [68, 95, 50, 109, 45, 97, 47], ⟨468, true, (98951/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [69, 96, 51, 110, 106, 15, 89], ⟨469, true, (21519/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 97, 52, 111, 45, 96, 3], ⟨679, true, (12747/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [71, 98, 53, 112, 103, 16, 14], ⟨689, true, (354093/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [71, 40, 53, 113, 121, 27, 115], ⟨16, true, (3193/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [71, 5, 109, 111, 110, 21], ⟨269, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [72, 6, 110, 112, 69, 59], ⟨156, false, (340043/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [14, 11, 109, 113, 51, 95, 8], ⟨169, true, (69783/500000)⟩⟩]
def state8 : List Endpoint := [⟨169, true, (69783/500000)⟩, ⟨156, false, (340043/500000)⟩, ⟨269, true, (34071/250000)⟩, ⟨16, true, (3193/25000)⟩, ⟨689, true, (354093/1000000)⟩, ⟨679, true, (12747/125000)⟩, ⟨469, true, (21519/62500)⟩, ⟨468, true, (98951/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [72, 6, 2, 114, 116, 105, 21], ⟨368, true, (29659/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [73, 96, 52, 26, 117, 106, 22], ⟨378, true, (44779/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [73, 96, 52, 113, 19, 109, 108], ⟨347, true, (76187/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [72, 7, 5, 112, 29, 102, 101], ⟨456, true, (39517/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [73, 92, 55, 27, 30, 103, 102], ⟨457, true, (30117/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [72, 100, 107, 2, 33, 120, 57], ⟨127, true, (173983/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [70, 96, 108, 20, 109, 26, 6], ⟨167, true, (25061/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [69, 95, 109, 5, 34, 115], ⟨279, true, (69991/500000)⟩⟩]
def state9 : List Endpoint := [⟨279, true, (69991/500000)⟩, ⟨167, true, (25061/200000)⟩, ⟨127, true, (173983/1000000)⟩, ⟨457, true, (30117/250000)⟩, ⟨456, true, (39517/200000)⟩, ⟨347, true, (76187/500000)⟩, ⟨378, true, (44779/250000)⟩, ⟨368, true, (29659/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨279, true, (69991/500000)⟩, ⟨167, true, (25061/200000)⟩, ⟨127, true, (173983/1000000)⟩, ⟨457, true, (30117/250000)⟩, ⟨456, true, (39517/200000)⟩, ⟨378, true, (44779/250000)⟩, ⟨368, true, (29659/250000)⟩, ⟨156, false, (340043/500000)⟩, ⟨269, true, (34071/250000)⟩, ⟨16, true, (3193/25000)⟩, ⟨689, true, (354093/1000000)⟩, ⟨679, true, (12747/125000)⟩, ⟨468, true, (98951/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨346, true, (5217/50000)⟩, ⟨467, true, (137323/1000000)⟩, ⟨357, true, (70193/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨59, true, (110691/1000000)⟩, ⟨235, true, (17379/50000)⟩, ⟨56, true, (291041/1000000)⟩, ⟨25, true, (169859/500000)⟩, ⟨24, true, (286177/1000000)⟩, ⟨168, true, (68123/500000)⟩, ⟨369, true, (24087/200000)⟩, ⟨178, true, (25903/250000)⟩, ⟨46, true, (100177/1000000)⟩, ⟨129, true, (1411/12500)⟩, ⟨248, true, (21567/200000)⟩, ⟨356, true, (8079/50000)⟩, ⟨15, true, (2729/25000)⟩, ⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨358, false, (28657455653/55000000000)⟩, ⟨135, false, (27241/31250)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨345, false, (17363788789/31250000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (74793/100000)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨38, false, (6080315273/10742187500)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨345, true, (4009/31250)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 15, 17, 18, 20, 22, 24, 26, 37, 38, 42, 43, 46, 52, 55, 57, 60, 61, 64, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 100, 101, 102, 103, 105, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [32, 60, 62, 3, 22, 21, 87], ⟨27, true, (165849/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [33, 61, 63, 4, 27, 21, 10], ⟨67, true, (137693/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [34, 62, 64, 5, 16, 31, 68], ⟨367, true, (21247/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [34, 16, 64, 65, 15, 26, 13], ⟨678, true, (4713/31250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [11, 5, 62, 64, 74, 73, 18], ⟨347, true, (154437/1000000)⟩⟩, ⟨.polynomial 55, [76, 59], ⟨89, true, (12621/31250)⟩⟩, ⟨.polynomial 56, [90, 54], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 57, [91, 57], ⟨58, true, (77921/200000)⟩⟩]
def state10 : List Endpoint := [⟨58, true, (77921/200000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨89, true, (12621/31250)⟩, ⟨347, true, (154437/1000000)⟩, ⟨678, true, (4713/31250)⟩, ⟨367, true, (21247/200000)⟩, ⟨67, true, (137693/1000000)⟩, ⟨27, true, (165849/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [5, 66], ⟨35, true, (141217/200000)⟩⟩, ⟨.polynomial 59, [82, 20], ⟨249, true, (350913/500000)⟩⟩, ⟨.polynomial 60, [83, 21], ⟨289, true, (350913/500000)⟩⟩, ⟨.polynomial 61, [10, 93, 85], ⟨25, true, (351849/1000000)⟩⟩, ⟨.polynomial 62, [95, 21, 78], ⟨13, true, (7843/25000)⟩⟩, ⟨.polynomial 63, [96, 93, 19], ⟨38, true, (76159/250000)⟩⟩, ⟨.polynomial 64, [96, 12, 72], ⟨56, true, (323693/1000000)⟩⟩, ⟨.polynomial 65, [94, 88, 12], ⟨237, true, (58447/200000)⟩⟩]
def state11 : List Endpoint := [⟨237, true, (58447/200000)⟩, ⟨56, true, (323693/1000000)⟩, ⟨38, true, (76159/250000)⟩, ⟨13, true, (7843/25000)⟩, ⟨25, true, (351849/1000000)⟩, ⟨289, true, (350913/500000)⟩, ⟨249, true, (350913/500000)⟩, ⟨35, true, (141217/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [95, 24, 40], ⟨239, true, (349719/1000000)⟩⟩, ⟨.polynomial 1, [93, 92, 21], ⟨245, true, (76717/200000)⟩⟩, ⟨.polynomial 67, [94, 91, 33], ⟨247, true, (323323/1000000)⟩⟩, ⟨.polynomial 68, [93, 21, 79], ⟨125, true, (359983/1000000)⟩⟩, ⟨.polynomial 69, [94, 20, 77], ⟨259, true, (162991/500000)⟩⟩, ⟨.polynomial 70, [94, 93, 17], ⟨278, true, (21051/62500)⟩⟩, ⟨.polynomial 71, [38, 87, 79], ⟨359, true, (163193/500000)⟩⟩, ⟨.polynomial 72, [28, 88, 79], ⟨389, true, (91279/250000)⟩⟩]
def state12 : List Endpoint := [⟨389, true, (91279/250000)⟩, ⟨359, true, (163193/500000)⟩, ⟨278, true, (21051/62500)⟩, ⟨259, true, (162991/500000)⟩, ⟨125, true, (359983/1000000)⟩, ⟨247, true, (323323/1000000)⟩, ⟨245, true, (76717/200000)⟩, ⟨239, true, (349719/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 73, [27, 86, 84], ⟨145, true, (76617/250000)⟩⟩, ⟨.polynomial 74, [87, 86, 38], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 75, [86, 84, 27], ⟨156, true, (62261/200000)⟩⟩, ⟨.polynomial 76, [52, 40, 83], ⟨189, true, (314681/1000000)⟩⟩, ⟨.polynomial 77, [15, 13, 111, 58, 80], ⟨16, true, (128139/1000000)⟩⟩, ⟨.polynomial 2, [20, 110, 16, 47, 78], ⟨15, true, (121107/1000000)⟩⟩, ⟨.polynomial 78, [17, 24, 16, 111, 79], ⟨18, true, (11689/62500)⟩⟩, ⟨.polynomial 3, [118, 20, 116, 58, 71], ⟨29, true, (57699/500000)⟩⟩]
def state13 : List Endpoint := [⟨29, true, (57699/500000)⟩, ⟨18, true, (11689/62500)⟩, ⟨15, true, (121107/1000000)⟩, ⟨16, true, (128139/1000000)⟩, ⟨189, true, (314681/1000000)⟩, ⟨156, true, (62261/200000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨145, true, (76617/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 4, [110, 22, 15, 60, 71], ⟨234, true, (117529/1000000)⟩⟩, ⟨.polynomial 5, [110, 108, 109, 13, 76], ⟨126, true, (56401/500000)⟩⟩, ⟨.polynomial 6, [110, 13, 24, 109, 77], ⟨269, true, (13853/100000)⟩⟩, ⟨.polynomial 79, [26, 103, 21, 105, 88], ⟨358, true, (25419/200000)⟩⟩, ⟨.polynomial 7, [29, 102, 119, 105, 87], ⟨346, true, (108111/1000000)⟩⟩, ⟨.polynomial 8, [28, 103, 120, 104, 88], ⟨356, true, (5103/31250)⟩⟩, ⟨.polynomial 9, [66, 101, 28, 102, 81], ⟨489, true, (13641/125000)⟩⟩, ⟨.polynomial 10, [108, 103, 107, 14, 77], ⟨148, true, (4987/40000)⟩⟩]
def state14 : List Endpoint := [⟨148, true, (4987/40000)⟩, ⟨489, true, (13641/125000)⟩, ⟨356, true, (5103/31250)⟩, ⟨346, true, (108111/1000000)⟩, ⟨358, true, (25419/200000)⟩, ⟨269, true, (13853/100000)⟩, ⟨126, true, (56401/500000)⟩, ⟨234, true, (117529/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨148, true, (4987/40000)⟩, ⟨489, true, (13641/125000)⟩, ⟨356, true, (5103/31250)⟩, ⟨346, true, (108111/1000000)⟩, ⟨358, true, (25419/200000)⟩, ⟨269, true, (13853/100000)⟩, ⟨126, true, (56401/500000)⟩, ⟨234, true, (117529/1000000)⟩, ⟨29, true, (57699/500000)⟩, ⟨18, true, (11689/62500)⟩, ⟨15, true, (121107/1000000)⟩, ⟨16, true, (128139/1000000)⟩, ⟨189, true, (314681/1000000)⟩, ⟨156, true, (62261/200000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨389, true, (91279/250000)⟩, ⟨359, true, (163193/500000)⟩, ⟨278, true, (21051/62500)⟩, ⟨247, true, (323323/1000000)⟩, ⟨245, true, (76717/200000)⟩, ⟨239, true, (349719/1000000)⟩, ⟨237, true, (58447/200000)⟩, ⟨56, true, (323693/1000000)⟩, ⟨38, true, (76159/250000)⟩, ⟨13, true, (7843/25000)⟩, ⟨25, true, (351849/1000000)⟩, ⟨289, true, (350913/500000)⟩, ⟨249, true, (350913/500000)⟩, ⟨35, true, (141217/200000)⟩, ⟨58, true, (77921/200000)⟩, ⟨89, true, (12621/31250)⟩, ⟨347, true, (154437/1000000)⟩, ⟨127, true, (173983/1000000)⟩, ⟨457, true, (30117/250000)⟩, ⟨456, true, (39517/200000)⟩, ⟨368, true, (29659/250000)⟩, ⟨468, true, (98951/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨235, true, (17379/50000)⟩, ⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨358, false, (28657455653/55000000000)⟩, ⟨135, false, (27241/31250)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨345, false, (17363788789/31250000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (74793/100000)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨345, true, (4009/31250)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 42, 43, 44, 46, 52, 53, 57, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [28, 81, 89, 39, 63], ⟨357, true, (28403/200000)⟩⟩, ⟨.polynomial 81, [29, 68, 11, 17, 46], ⟨59, true, (60337/500000)⟩⟩, ⟨.polynomial 12, [26, 16, 90, 79, 45], ⟨14, true, (49443/250000)⟩⟩, ⟨.polynomial 14, [26, 75, 32, 79, 47], ⟨48, true, (123913/1000000)⟩⟩, ⟨.polynomial 15, [89, 5, 30, 80, 46], ⟨248, true, (54651/500000)⟩⟩, ⟨.polynomial 16, [13, 19, 93, 32, 61], ⟨129, true, (14961/125000)⟩⟩, ⟨.polynomial 17, [26, 70, 32, 79, 48], ⟨279, true, (141729/1000000)⟩⟩, ⟨.polynomial 82, [43, 15, 94, 34, 3, 12, 55], ⟨46, true, (13389/125000)⟩⟩]
def state15 : List Endpoint := [⟨46, true, (13389/125000)⟩, ⟨279, true, (141729/1000000)⟩, ⟨129, true, (14961/125000)⟩, ⟨248, true, (54651/500000)⟩, ⟨48, true, (123913/1000000)⟩, ⟨14, true, (49443/250000)⟩, ⟨59, true, (60337/500000)⟩, ⟨357, true, (28403/200000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 83, [22, 94, 2, 11, 35, 82, 59], ⟨369, true, (30419/250000)⟩⟩, ⟨.polynomial 84, [4, 0, 10, 95, 36, 44, 57], ⟨346, true, (15223/125000)⟩⟩, ⟨.polynomial 27, [22, 96, 36, 84, 4, 45, 59], ⟨369, true, (64837/500000)⟩⟩, ⟨.polynomial 28, [36, 81, 92, 8, 100, 95, 52], ⟨27, true, (42501/250000)⟩⟩, ⟨.polynomial 32, [40, 82, 22, 43, 36, 45, 57], ⟨47, true, (7007/50000)⟩⟩, ⟨.polynomial 85, [8, 78, 14, 94, 39, 46, 63], ⟨578, true, (4787/40000)⟩⟩, ⟨.polynomial 86, [18, 25, 43, 88, 37, 27, 74], ⟨168, true, (169039/1000000)⟩⟩, ⟨.polynomial 87, [10, 52, 16, 47, 41, 85, 65], ⟨178, true, (110887/1000000)⟩⟩]
def state16 : List Endpoint := [⟨178, true, (110887/1000000)⟩, ⟨168, true, (169039/1000000)⟩, ⟨578, true, (4787/40000)⟩, ⟨47, true, (7007/50000)⟩, ⟨27, true, (42501/250000)⟩, ⟨369, true, (64837/500000)⟩, ⟨346, true, (15223/125000)⟩, ⟨369, true, (30419/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 88, [44, 53, 26, 89, 40, 81, 61], ⟨79, true, (5681/40000)⟩⟩, ⟨.polynomial 35, [24, 81, 35, 32, 38, 18, 65], ⟨347, true, (183597/1000000)⟩⟩, ⟨.polynomial 37, [6, 107, 99], ⟨25, true, (89001/250000)⟩⟩, ⟨.polynomial 40, [109, 30, 93], ⟨13, true, (314139/1000000)⟩⟩, ⟨.polynomial 42, [106, 102, 22], ⟨235, true, (21831/62500)⟩⟩, ⟨.polynomial 43, [107, 27, 95], ⟨123, true, (149401/500000)⟩⟩, ⟨.polynomial 44, [108, 27, 11], ⟨239, true, (90301/250000)⟩⟩, ⟨.polynomial 47, [104, 16, 88], ⟨259, true, (327729/1000000)⟩⟩]
def state17 : List Endpoint := [⟨259, true, (327729/1000000)⟩, ⟨239, true, (90301/250000)⟩, ⟨123, true, (149401/500000)⟩, ⟨235, true, (21831/62500)⟩, ⟨13, true, (314139/1000000)⟩, ⟨25, true, (89001/250000)⟩, ⟨347, true, (183597/1000000)⟩, ⟨79, true, (5681/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [6, 97, 93], ⟨349, true, (369597/1000000)⟩⟩, ⟨.polynomial 89, [24, 98, 90], ⟨359, true, (65603/200000)⟩⟩, ⟨.polynomial 52, [10, 63, 90], ⟨189, true, (80489/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [90, 108, 116, 15, 55, 6], ⟨357, true, (142247/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [91, 109, 117, 16, 24, 23, 100], ⟨478, true, (99363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [91, 108, 116, 121, 16, 47, 0], ⟨467, true, (144999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [90, 32, 52, 120, 10, 40], ⟨16, true, (129569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [91, 33, 53, 121, 89, 5], ⟨369, false, (49713/125000)⟩⟩]
def state18 : List Endpoint := [⟨369, false, (49713/125000)⟩, ⟨16, true, (129569/1000000)⟩, ⟨467, true, (144999/1000000)⟩, ⟨478, true, (99363/1000000)⟩, ⟨357, true, (142247/1000000)⟩, ⟨189, true, (80489/250000)⟩, ⟨359, true, (65603/200000)⟩, ⟨349, true, (369597/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [91, 106, 1, 122, 28, 108, 32], ⟨468, true, (101887/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [90, 66, 122, 20, 121, 47, 100], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [88, 108, 40, 120, 61, 9, 48], ⟨469, true, (92959/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [89, 109, 41, 121, 28, 108, 1], ⟨679, true, (103959/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [90, 110, 42, 122, 62, 51, 9], ⟨689, true, (38333/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [90, 26, 42, 123, 130, 17, 125], ⟨16, true, (66979/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [90, 72, 120, 121, 65, 14], ⟨269, true, (69383/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [89, 4, 0, 122, 124, 115, 54], ⟨368, true, (121881/1000000)⟩⟩]
def state19 : List Endpoint := [⟨368, true, (121881/1000000)⟩, ⟨269, true, (69383/500000)⟩, ⟨16, true, (66979/500000)⟩, ⟨689, true, (38333/100000)⟩, ⟨679, true, (103959/1000000)⟩, ⟨469, true, (92959/250000)⟩, ⟨179, true, (15181/125000)⟩, ⟨468, true, (101887/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨368, true, (121881/1000000)⟩, ⟨269, true, (69383/500000)⟩, ⟨16, true, (66979/500000)⟩, ⟨689, true, (38333/100000)⟩, ⟨679, true, (103959/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨468, true, (101887/1000000)⟩, ⟨369, false, (49713/125000)⟩, ⟨467, true, (144999/1000000)⟩, ⟨478, true, (99363/1000000)⟩, ⟨357, true, (142247/1000000)⟩, ⟨189, true, (80489/250000)⟩, ⟨239, true, (90301/250000)⟩, ⟨123, true, (149401/500000)⟩, ⟨235, true, (21831/62500)⟩, ⟨25, true, (89001/250000)⟩, ⟨347, true, (183597/1000000)⟩, ⟨79, true, (5681/40000)⟩, ⟨178, true, (110887/1000000)⟩, ⟨168, true, (169039/1000000)⟩, ⟨578, true, (4787/40000)⟩, ⟨47, true, (7007/50000)⟩, ⟨369, true, (64837/500000)⟩, ⟨346, true, (15223/125000)⟩, ⟨46, true, (13389/125000)⟩, ⟨279, true, (141729/1000000)⟩, ⟨129, true, (14961/125000)⟩, ⟨248, true, (54651/500000)⟩, ⟨48, true, (123913/1000000)⟩, ⟨59, true, (60337/500000)⟩, ⟨356, true, (5103/31250)⟩, ⟨18, true, (11689/62500)⟩, ⟨15, true, (121107/1000000)⟩, ⟨389, true, (91279/250000)⟩, ⟨278, true, (21051/62500)⟩, ⟨247, true, (323323/1000000)⟩, ⟨245, true, (76717/200000)⟩, ⟨56, true, (323693/1000000)⟩, ⟨289, true, (350913/500000)⟩, ⟨89, true, (12621/31250)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨358, false, (28657455653/55000000000)⟩, ⟨135, false, (27241/31250)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨345, false, (17363788789/31250000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨345, true, (4009/31250)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 38, 42, 49, 50, 55, 57, 58, 59, 62, 66, 70, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [51, 68, 25, 35, 84, 75, 33], ⟨378, true, (19341/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [50, 4, 2, 79, 37, 72, 71], ⟨456, true, (1761/8000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [51, 65, 27, 36, 38, 73, 72], ⟨457, true, (61921/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [50, 71, 75, 19, 16, 86, 29], ⟨127, true, (180369/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [47, 67, 76, 3, 16, 42], ⟨279, true, (143277/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [47, 72, 74, 2, 29, 42, 7], ⟨67, true, (148899/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [48, 73, 75, 3, 29, 36, 79], ⟨367, true, (3419/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [48, 12, 75, 76, 35, 38, 46], ⟨78, true, (92379/500000)⟩⟩]
def state20 : List Endpoint := [⟨78, true, (92379/500000)⟩, ⟨367, true, (3419/31250)⟩, ⟨67, true, (148899/1000000)⟩, ⟨279, true, (143277/1000000)⟩, ⟨127, true, (180369/1000000)⟩, ⟨457, true, (61921/500000)⟩, ⟨456, true, (1761/8000)⟩, ⟨378, true, (19341/100000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [49, 13, 76, 77, 14, 27, 11], ⟨678, true, (2558/15625)⟩⟩, ⟨.polynomial 90, [20, 52], ⟨139, true, (201849/1000000)⟩⟩, ⟨.polynomial 58, [3, 75], ⟨35, true, (354629/500000)⟩⟩, ⟨.polynomial 59, [90, 15], ⟨249, true, (703809/1000000)⟩⟩, ⟨.polynomial 60, [91, 16], ⟨289, true, (703809/1000000)⟩⟩, ⟨.polynomial 62, [102, 15, 86], ⟨13, true, (159979/500000)⟩⟩, ⟨.polynomial 63, [103, 100, 14], ⟨38, true, (307881/1000000)⟩⟩, ⟨.polynomial 91, [36, 103, 12], ⟨45, true, (178491/500000)⟩⟩]
def state21 : List Endpoint := [⟨45, true, (178491/500000)⟩, ⟨38, true, (307881/1000000)⟩, ⟨13, true, (159979/500000)⟩, ⟨289, true, (703809/1000000)⟩, ⟨249, true, (703809/1000000)⟩, ⟨35, true, (354629/500000)⟩, ⟨139, true, (201849/1000000)⟩, ⟨678, true, (2558/15625)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [104, 10, 81], ⟨56, true, (334899/1000000)⟩⟩, ⟨.polynomial 92, [105, 9, 37], ⟨58, true, (397433/1000000)⟩⟩, ⟨.polynomial 93, [10, 35, 81], ⟨89, true, (419783/1000000)⟩⟩, ⟨.polynomial 66, [104, 20, 41], ⟨239, true, (2259/6250)⟩⟩, ⟨.polynomial 1, [102, 101, 18], ⟨245, true, (3249/8000)⟩⟩, ⟨.polynomial 67, [103, 100, 29], ⟨247, true, (330999/1000000)⟩⟩, ⟨.polynomial 68, [102, 18, 89], ⟨125, true, (366369/1000000)⟩⟩, ⟨.polynomial 69, [103, 18, 87], ⟨259, true, (329277/1000000)⟩⟩]
def state22 : List Endpoint := [⟨259, true, (329277/1000000)⟩, ⟨125, true, (366369/1000000)⟩, ⟨247, true, (330999/1000000)⟩, ⟨245, true, (3249/8000)⟩, ⟨239, true, (2259/6250)⟩, ⟨89, true, (419783/1000000)⟩, ⟨58, true, (397433/1000000)⟩, ⟨56, true, (334899/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 70, [103, 102, 15], ⟨278, true, (21857/62500)⟩⟩, ⟨.polynomial 71, [35, 97, 89], ⟨359, true, (328247/1000000)⟩⟩, ⟨.polynomial 72, [25, 98, 89], ⟨389, true, (37941/100000)⟩⟩, ⟨.polynomial 73, [24, 96, 94], ⟨145, true, (154921/500000)⟩⟩, ⟨.polynomial 74, [97, 96, 33], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 76, [47, 34, 92], ⟨189, true, (65067/200000)⟩⟩, ⟨.polynomial 77, [16, 13, 119, 62, 89], ⟨16, true, (135843/1000000)⟩⟩, ⟨.polynomial 2, [20, 118, 17, 60, 88], ⟨15, true, (126149/1000000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (126149/1000000)⟩, ⟨16, true, (135843/1000000)⟩, ⟨189, true, (65067/200000)⟩, ⟨149, true, (38431/125000)⟩, ⟨145, true, (154921/500000)⟩, ⟨389, true, (37941/100000)⟩, ⟨359, true, (328247/1000000)⟩, ⟨278, true, (21857/62500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨15, true, (126149/1000000)⟩, ⟨16, true, (135843/1000000)⟩, ⟨189, true, (65067/200000)⟩, ⟨149, true, (38431/125000)⟩, ⟨145, true, (154921/500000)⟩, ⟨389, true, (37941/100000)⟩, ⟨359, true, (328247/1000000)⟩, ⟨278, true, (21857/62500)⟩, ⟨259, true, (329277/1000000)⟩, ⟨125, true, (366369/1000000)⟩, ⟨247, true, (330999/1000000)⟩, ⟨245, true, (3249/8000)⟩, ⟨239, true, (2259/6250)⟩, ⟨89, true, (419783/1000000)⟩, ⟨58, true, (397433/1000000)⟩, ⟨56, true, (334899/1000000)⟩, ⟨45, true, (178491/500000)⟩, ⟨38, true, (307881/1000000)⟩, ⟨13, true, (159979/500000)⟩, ⟨289, true, (703809/1000000)⟩, ⟨249, true, (703809/1000000)⟩, ⟨35, true, (354629/500000)⟩, ⟨139, true, (201849/1000000)⟩, ⟨78, true, (92379/500000)⟩, ⟨127, true, (180369/1000000)⟩, ⟨457, true, (61921/500000)⟩, ⟨456, true, (1761/8000)⟩, ⟨368, true, (121881/1000000)⟩, ⟨689, true, (38333/100000)⟩, ⟨179, true, (15181/125000)⟩, ⟨369, false, (49713/125000)⟩, ⟨478, true, (99363/1000000)⟩, ⟨235, true, (21831/62500)⟩, ⟨25, true, (89001/250000)⟩, ⟨347, true, (183597/1000000)⟩, ⟨369, true, (64837/500000)⟩, ⟨129, true, (14961/125000)⟩, ⟨248, true, (54651/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨358, false, (28657455653/55000000000)⟩, ⟨135, false, (27241/31250)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨345, false, (17363788789/31250000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨345, true, (4009/31250)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 28, 29, 30, 32, 35, 37, 39, 41, 46, 47, 48, 54, 58, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 3, [90, 19, 88, 36, 48], ⟨29, true, (117883/1000000)⟩⟩, ⟨.polynomial 5, [82, 80, 81, 10, 51], ⟨126, true, (113663/1000000)⟩⟩, ⟨.polynomial 6, [82, 10, 22, 81, 52], ⟨269, true, (69621/500000)⟩⟩, ⟨.polynomial 79, [24, 76, 20, 78, 61], ⟨358, true, (63979/500000)⟩⟩, ⟨.polynomial 8, [25, 75, 91, 76, 60], ⟨356, true, (81873/500000)⟩⟩, ⟨.polynomial 9, [42, 73, 25, 74, 55], ⟨489, true, (109593/1000000)⟩⟩, ⟨.polynomial 10, [80, 75, 79, 10, 52], ⟨148, true, (3131/25000)⟩⟩, ⟨.polynomial 80, [28, 85, 93, 39, 67], ⟨357, true, (71337/500000)⟩⟩]
def state24 : List Endpoint := [⟨357, true, (71337/500000)⟩, ⟨148, true, (3131/25000)⟩, ⟨489, true, (109593/1000000)⟩, ⟨356, true, (81873/500000)⟩, ⟨358, true, (63979/500000)⟩, ⟨269, true, (69621/500000)⟩, ⟨126, true, (113663/1000000)⟩, ⟨29, true, (117883/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 94, [29, 77, 24, 4, 60], ⟨345, true, (5157/40000)⟩⟩, ⟨.polynomial 81, [30, 73, 9, 15, 53], ⟨59, true, (12317/100000)⟩⟩, ⟨.polynomial 12, [28, 13, 95, 84, 52], ⟨14, true, (202097/1000000)⟩⟩, ⟨.polynomial 14, [28, 80, 25, 84, 54], ⟨48, true, (125889/1000000)⟩⟩, ⟨.polynomial 15, [94, 6, 31, 85, 53], ⟨248, true, (1713/15625)⟩⟩, ⟨.polynomial 16, [12, 16, 98, 33, 66], ⟨129, true, (30321/250000)⟩⟩, ⟨.polynomial 17, [26, 75, 33, 84, 55], ⟨279, true, (143577/1000000)⟩⟩, ⟨.polynomial 95, [17, 102, 28, 86, 100, 42, 45], ⟨18, true, (202741/1000000)⟩⟩]
def state25 : List Endpoint := [⟨18, true, (202741/1000000)⟩, ⟨279, true, (143577/1000000)⟩, ⟨129, true, (30321/250000)⟩, ⟨248, true, (1713/15625)⟩, ⟨48, true, (125889/1000000)⟩, ⟨14, true, (202097/1000000)⟩, ⟨59, true, (12317/100000)⟩, ⟨345, true, (5157/40000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 84, [3, 51, 10, 99, 36, 43, 63], ⟨346, true, (25151/200000)⟩⟩, ⟨.polynomial 27, [19, 100, 36, 88, 3, 44, 65], ⟨369, true, (131771/1000000)⟩⟩, ⟨.polynomial 28, [51, 85, 96, 7, 104, 99, 58], ⟨27, true, (10713/62500)⟩⟩, ⟨.polynomial 32, [40, 86, 19, 53, 37, 44, 63], ⟨47, true, (147693/1000000)⟩⟩, ⟨.polynomial 96, [102, 86, 25, 30, 32, 51, 67], ⟨347, true, (194183/1000000)⟩⟩, ⟨.polynomial 85, [8, 83, 15, 99, 40, 46, 70], ⟨578, true, (61371/500000)⟩⟩, ⟨.polynomial 87, [9, 51, 16, 46, 41, 89, 71], ⟨178, true, (14057/125000)⟩⟩, ⟨.polynomial 97, [41, 51, 45, 107, 108, 50, 78], ⟨168, true, (46069/250000)⟩⟩]
def state26 : List Endpoint := [⟨168, true, (46069/250000)⟩, ⟨178, true, (14057/125000)⟩, ⟨578, true, (61371/500000)⟩, ⟨347, true, (194183/1000000)⟩, ⟨47, true, (147693/1000000)⟩, ⟨27, true, (10713/62500)⟩, ⟨369, true, (131771/1000000)⟩, ⟨346, true, (25151/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 88, [45, 53, 24, 94, 42, 86, 68], ⟨79, true, (18301/125000)⟩⟩, ⟨.polynomial 37, [6, 111, 103], ⟨25, true, (11169/31250)⟩⟩, ⟨.polynomial 40, [113, 27, 97], ⟨13, true, (321843/1000000)⟩⟩, ⟨.polynomial 98, [50, 2, 88], ⟨89, true, (212083/500000)⟩⟩, ⟨.polynomial 42, [111, 107, 23], ⟨235, true, (174873/500000)⟩⟩, ⟨.polynomial 43, [112, 27, 100], ⟨123, true, (299663/1000000)⟩⟩, ⟨.polynomial 44, [113, 27, 12], ⟨239, true, (364013/1000000)⟩⟩, ⟨.polynomial 47, [109, 16, 93], ⟨259, true, (329577/1000000)⟩⟩]
def state27 : List Endpoint := [⟨259, true, (329577/1000000)⟩, ⟨239, true, (364013/1000000)⟩, ⟨123, true, (299663/1000000)⟩, ⟨235, true, (174873/500000)⟩, ⟨89, true, (212083/500000)⟩, ⟨13, true, (321843/1000000)⟩, ⟨25, true, (11169/31250)⟩, ⟨79, true, (18301/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨259, true, (329577/1000000)⟩, ⟨239, true, (364013/1000000)⟩, ⟨123, true, (299663/1000000)⟩, ⟨235, true, (174873/500000)⟩, ⟨89, true, (212083/500000)⟩, ⟨13, true, (321843/1000000)⟩, ⟨25, true, (11169/31250)⟩, ⟨79, true, (18301/125000)⟩, ⟨168, true, (46069/250000)⟩, ⟨178, true, (14057/125000)⟩, ⟨578, true, (61371/500000)⟩, ⟨347, true, (194183/1000000)⟩, ⟨47, true, (147693/1000000)⟩, ⟨27, true, (10713/62500)⟩, ⟨369, true, (131771/1000000)⟩, ⟨346, true, (25151/200000)⟩, ⟨18, true, (202741/1000000)⟩, ⟨279, true, (143577/1000000)⟩, ⟨129, true, (30321/250000)⟩, ⟨248, true, (1713/15625)⟩, ⟨48, true, (125889/1000000)⟩, ⟨59, true, (12317/100000)⟩, ⟨345, true, (5157/40000)⟩, ⟨357, true, (71337/500000)⟩, ⟨148, true, (3131/25000)⟩, ⟨356, true, (81873/500000)⟩, ⟨126, true, (113663/1000000)⟩, ⟨15, true, (126149/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨389, true, (37941/100000)⟩, ⟨278, true, (21857/62500)⟩, ⟨247, true, (330999/1000000)⟩, ⟨245, true, (3249/8000)⟩, ⟨56, true, (334899/1000000)⟩, ⟨289, true, (703809/1000000)⟩, ⟨249, true, (703809/1000000)⟩, ⟨35, true, (354629/500000)⟩, ⟨457, true, (61921/500000)⟩, ⟨456, true, (1761/8000)⟩, ⟨179, true, (15181/125000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨358, false, (28657455653/55000000000)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨345, false, (17363788789/31250000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 30, 32, 35, 37, 39, 42, 43, 47, 51, 52, 53, 57, 58, 61, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 49, [11, 69, 65], ⟨349, true, (380183/1000000)⟩⟩, ⟨.polynomial 89, [24, 70, 62], ⟨359, true, (164337/500000)⟩⟩, ⟨.polynomial 52, [11, 41, 62], ⟨189, true, (40863/125000)⟩⟩, ⟨.polynomial 99, [36, 57], ⟨46, true, (54507/500000)⟩⟩, ⟨.polynomial 100, [26], ⟨135, false, (34843/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [64, 81, 89, 18, 41, 8], ⟨357, true, (28547/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [65, 82, 90, 19, 26, 25, 74], ⟨478, true, (49837/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [65, 81, 89, 94, 19, 38, 0], ⟨467, true, (36957/250000)⟩⟩]
def state28 : List Endpoint := [⟨467, true, (36957/250000)⟩, ⟨478, true, (49837/500000)⟩, ⟨357, true, (28547/200000)⟩, ⟨135, false, (34843/40000)⟩, ⟨46, true, (54507/500000)⟩, ⟨189, true, (40863/125000)⟩, ⟨359, true, (164337/500000)⟩, ⟨349, true, (380183/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [65, 33, 41, 93, 13, 35], ⟨16, true, (27421/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [66, 34, 42, 94, 64, 7], ⟨369, false, (386977/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [66, 80, 1, 95, 30, 82, 34], ⟨468, true, (12781/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [67, 81, 2, 96, 18, 80, 50], ⟨679, true, (104623/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [66, 49, 96, 24, 95, 40, 75], ⟨179, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [65, 83, 39, 94, 48, 12, 41], ⟨469, true, (188177/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [66, 84, 40, 95, 48, 43, 11], ⟨689, true, (12173/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [66, 53, 92, 93, 50, 15], ⟨269, true, (69641/500000)⟩⟩]
def state29 : List Endpoint := [⟨269, true, (69641/500000)⟩, ⟨689, true, (12173/31250)⟩, ⟨469, true, (188177/500000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨679, true, (104623/1000000)⟩, ⟨468, true, (12781/125000)⟩, ⟨369, false, (386977/1000000)⟩, ⟨16, true, (27421/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [66, 2, 0, 94, 96, 88, 45], ⟨368, true, (61699/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [67, 82, 34, 48, 97, 89, 46], ⟨378, true, (201193/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [66, 3, 2, 92, 50, 86, 85], ⟨456, true, (58051/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [67, 79, 36, 49, 51, 87, 86], ⟨457, true, (63117/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [66, 85, 89, 31, 22, 99, 38], ⟨127, true, (90851/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [64, 81, 90, 3, 22, 55], ⟨279, true, (143923/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [64, 86, 88, 2, 18, 55, 13], ⟨67, true, (4773/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [65, 87, 89, 3, 38, 48, 93], ⟨367, true, (5507/50000)⟩⟩]
def state30 : List Endpoint := [⟨367, true, (5507/50000)⟩, ⟨67, true, (4773/31250)⟩, ⟨279, true, (143923/1000000)⟩, ⟨127, true, (90851/500000)⟩, ⟨457, true, (63117/500000)⟩, ⟨456, true, (58051/250000)⟩, ⟨378, true, (201193/1000000)⟩, ⟨368, true, (61699/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [65, 11, 89, 90, 44, 40, 28], ⟨78, true, (9621/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [66, 12, 90, 91, 14, 33, 10], ⟨678, true, (41937/250000)⟩⟩, ⟨.polynomial 90, [23, 69], ⟨139, true, (204951/1000000)⟩⟩, ⟨.polynomial 58, [3, 89], ⟨35, true, (70999/100000)⟩⟩, ⟨.polynomial 59, [103, 16], ⟨249, true, (704473/1000000)⟩⟩, ⟨.polynomial 60, [104, 17], ⟨289, true, (704473/1000000)⟩⟩, ⟨.polynomial 62, [115, 21, 100], ⟨13, true, (64621/200000)⟩⟩, ⟨.polynomial 63, [116, 113, 14], ⟨38, true, (154699/500000)⟩⟩]
def state31 : List Endpoint := [⟨38, true, (154699/500000)⟩, ⟨13, true, (64621/200000)⟩, ⟨289, true, (704473/1000000)⟩, ⟨249, true, (704473/1000000)⟩, ⟨35, true, (70999/100000)⟩, ⟨139, true, (204951/1000000)⟩, ⟨678, true, (41937/250000)⟩, ⟨78, true, (9621/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨38, true, (154699/500000)⟩, ⟨13, true, (64621/200000)⟩, ⟨289, true, (704473/1000000)⟩, ⟨249, true, (704473/1000000)⟩, ⟨35, true, (70999/100000)⟩, ⟨139, true, (204951/1000000)⟩, ⟨678, true, (41937/250000)⟩, ⟨78, true, (9621/50000)⟩, ⟨67, true, (4773/31250)⟩, ⟨279, true, (143923/1000000)⟩, ⟨127, true, (90851/500000)⟩, ⟨457, true, (63117/500000)⟩, ⟨456, true, (58051/250000)⟩, ⟨378, true, (201193/1000000)⟩, ⟨368, true, (61699/500000)⟩, ⟨269, true, (69641/500000)⟩, ⟨689, true, (12173/31250)⟩, ⟨179, true, (121903/1000000)⟩, ⟨369, false, (386977/1000000)⟩, ⟨467, true, (36957/250000)⟩, ⟨478, true, (49837/500000)⟩, ⟨357, true, (28547/200000)⟩, ⟨135, false, (34843/40000)⟩, ⟨235, true, (174873/500000)⟩, ⟨25, true, (11169/31250)⟩, ⟨79, true, (18301/125000)⟩, ⟨178, true, (14057/125000)⟩, ⟨578, true, (61371/500000)⟩, ⟨347, true, (194183/1000000)⟩, ⟨369, true, (131771/1000000)⟩, ⟨129, true, (30321/250000)⟩, ⟨248, true, (1713/15625)⟩, ⟨59, true, (12317/100000)⟩, ⟨15, true, (126149/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨358, false, (28657455653/55000000000)⟩, ⟨345, false, (17363788789/31250000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 24, 25, 26, 27, 35, 38, 39, 41, 42, 43, 46, 50, 51, 53, 59, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 64, [77, 8, 55], ⟨56, true, (21171/62500)⟩⟩, ⟨.polynomial 92, [78, 8, 28], ⟨58, true, (204081/500000)⟩⟩, ⟨.polynomial 93, [9, 27, 55], ⟨89, true, (107957/250000)⟩⟩, ⟨.polynomial 66, [77, 18, 32], ⟨239, true, (364053/1000000)⟩⟩, ⟨.polynomial 1, [75, 74, 16], ⟨245, true, (104551/250000)⟩⟩, ⟨.polynomial 67, [76, 73, 24], ⟨247, true, (83457/250000)⟩⟩, ⟨.polynomial 68, [75, 16, 63], ⟨125, true, (183851/500000)⟩⟩, ⟨.polynomial 69, [76, 16, 61], ⟨259, true, (329923/1000000)⟩⟩]
def state32 : List Endpoint := [⟨259, true, (329923/1000000)⟩, ⟨125, true, (183851/500000)⟩, ⟨247, true, (83457/250000)⟩, ⟨245, true, (104551/250000)⟩, ⟨239, true, (364053/1000000)⟩, ⟨89, true, (107957/250000)⟩, ⟨58, true, (204081/500000)⟩, ⟨56, true, (21171/62500)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 70, [76, 75, 14], ⟨278, true, (88437/250000)⟩⟩, ⟨.polynomial 71, [30, 71, 63], ⟨359, true, (65747/200000)⟩⟩, ⟨.polynomial 72, [23, 72, 63], ⟨389, true, (387193/1000000)⟩⟩, ⟨.polynomial 73, [22, 70, 68], ⟨145, true, (156117/500000)⟩⟩, ⟨.polynomial 74, [71, 70, 29], ⟨149, true, (307903/1000000)⟩⟩, ⟨.polynomial 76, [39, 30, 66], ⟨189, true, (327359/1000000)⟩⟩, ⟨.polynomial 77, [15, 13, 92, 47, 64], ⟨16, true, (34753/250000)⟩⟩, ⟨.polynomial 2, [19, 91, 16, 47, 63], ⟨15, true, (63831/500000)⟩⟩]
def state33 : List Endpoint := [⟨15, true, (63831/500000)⟩, ⟨16, true, (34753/250000)⟩, ⟨189, true, (327359/1000000)⟩, ⟨149, true, (307903/1000000)⟩, ⟨145, true, (156117/500000)⟩, ⟨389, true, (387193/1000000)⟩, ⟨359, true, (65747/200000)⟩, ⟨278, true, (88437/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 3, [97, 18, 95, 46, 58], ⟨29, true, (14811/125000)⟩⟩, ⟨.polynomial 5, [89, 87, 88, 10, 61], ⟨126, true, (113843/1000000)⟩⟩, ⟨.polynomial 6, [89, 10, 21, 88, 62], ⟨269, true, (69709/500000)⟩⟩, ⟨.polynomial 8, [23, 82, 97, 83, 68], ⟨356, true, (3277/20000)⟩⟩, ⟨.polynomial 9, [51, 80, 23, 81, 64], ⟨489, true, (109727/1000000)⟩⟩, ⟨.polynomial 10, [87, 82, 86, 9, 61], ⟨148, true, (3141/25000)⟩⟩, ⟨.polynomial 80, [26, 91, 99, 45, 74], ⟨357, true, (142833/1000000)⟩⟩, ⟨.polynomial 81, [27, 79, 7, 13, 45], ⟨59, true, (6199/50000)⟩⟩]
def state34 : List Endpoint := [⟨59, true, (6199/50000)⟩, ⟨357, true, (142833/1000000)⟩, ⟨148, true, (3141/25000)⟩, ⟨489, true, (109727/1000000)⟩, ⟨356, true, (3277/20000)⟩, ⟨269, true, (69709/500000)⟩, ⟨126, true, (113843/1000000)⟩, ⟨29, true, (14811/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 12, [25, 11, 100, 90, 62], ⟨14, true, (50929/250000)⟩⟩, ⟨.polynomial 14, [25, 86, 23, 90, 64], ⟨48, true, (5123/40000)⟩⟩, ⟨.polynomial 15, [99, 5, 28, 91, 63], ⟨248, true, (5487/50000)⟩⟩, ⟨.polynomial 16, [10, 14, 103, 30, 73], ⟨129, true, (30411/250000)⟩⟩, ⟨.polynomial 17, [24, 81, 30, 90, 65], ⟨279, true, (72009/500000)⟩⟩, ⟨.polynomial 95, [15, 107, 26, 92, 105, 43, 47], ⟨18, true, (106053/500000)⟩⟩, ⟨.polynomial 84, [3, 59, 9, 104, 33, 44, 71], ⟨346, true, (398/3125)⟩⟩, ⟨.polynomial 27, [17, 105, 33, 94, 3, 45, 73], ⟨369, true, (66171/500000)⟩⟩]
def state35 : List Endpoint := [⟨369, true, (66171/500000)⟩, ⟨346, true, (398/3125)⟩, ⟨18, true, (106053/500000)⟩, ⟨279, true, (72009/500000)⟩, ⟨129, true, (30411/250000)⟩, ⟨248, true, (5487/50000)⟩, ⟨48, true, (5123/40000)⟩, ⟨14, true, (50929/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 28, [56, 91, 101, 7, 109, 104, 68], ⟨27, true, (171909/1000000)⟩⟩, ⟨.polynomial 32, [37, 92, 17, 61, 34, 44, 55], ⟨47, true, (37771/250000)⟩⟩, ⟨.polynomial 96, [107, 92, 23, 28, 30, 54, 75], ⟨347, true, (198799/1000000)⟩⟩, ⟨.polynomial 85, [8, 89, 14, 104, 37, 46, 78], ⟨578, true, (24957/200000)⟩⟩, ⟨.polynomial 87, [9, 53, 15, 46, 38, 95, 79], ⟨178, true, (14099/125000)⟩⟩, ⟨.polynomial 97, [38, 53, 42, 112, 113, 51, 85], ⟨168, true, (188669/1000000)⟩⟩, ⟨.polynomial 88, [42, 55, 22, 100, 39, 92, 60], ⟨79, true, (29497/200000)⟩⟩, ⟨.polynomial 37, [6, 116, 108], ⟨25, true, (357909/1000000)⟩⟩]
def state36 : List Endpoint := [⟨25, true, (357909/1000000)⟩, ⟨79, true, (29497/200000)⟩, ⟨168, true, (188669/1000000)⟩, ⟨178, true, (14099/125000)⟩, ⟨578, true, (24957/200000)⟩, ⟨347, true, (198799/1000000)⟩, ⟨47, true, (37771/250000)⟩, ⟨27, true, (171909/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨25, true, (357909/1000000)⟩, ⟨79, true, (29497/200000)⟩, ⟨168, true, (188669/1000000)⟩, ⟨178, true, (14099/125000)⟩, ⟨578, true, (24957/200000)⟩, ⟨347, true, (198799/1000000)⟩, ⟨47, true, (37771/250000)⟩, ⟨27, true, (171909/1000000)⟩, ⟨369, true, (66171/500000)⟩, ⟨346, true, (398/3125)⟩, ⟨18, true, (106053/500000)⟩, ⟨279, true, (72009/500000)⟩, ⟨129, true, (30411/250000)⟩, ⟨248, true, (5487/50000)⟩, ⟨48, true, (5123/40000)⟩, ⟨59, true, (6199/50000)⟩, ⟨357, true, (142833/1000000)⟩, ⟨148, true, (3141/25000)⟩, ⟨356, true, (3277/20000)⟩, ⟨269, true, (69709/500000)⟩, ⟨126, true, (113843/1000000)⟩, ⟨15, true, (63831/500000)⟩, ⟨16, true, (34753/250000)⟩, ⟨149, true, (307903/1000000)⟩, ⟨389, true, (387193/1000000)⟩, ⟨278, true, (88437/250000)⟩, ⟨247, true, (83457/250000)⟩, ⟨245, true, (104551/250000)⟩, ⟨56, true, (21171/62500)⟩, ⟨289, true, (704473/1000000)⟩, ⟨249, true, (704473/1000000)⟩, ⟨35, true, (70999/100000)⟩, ⟨78, true, (9621/50000)⟩, ⟨457, true, (63117/500000)⟩, ⟨456, true, (58051/250000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨358, false, (28657455653/55000000000)⟩, ⟨345, false, (17363788789/31250000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 24, 25, 27, 29, 31, 34, 35, 39, 42, 43, 44, 47, 51, 52, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 39, [52, 80, 28], ⟨356, false, (54997/125000)⟩⟩, ⟨.polynomial 40, [81, 23, 66], ⟨13, true, (81253/250000)⟩⟩, ⟨.polynomial 98, [34, 3, 57], ⟨89, true, (86581/200000)⟩⟩, ⟨.polynomial 42, [79, 75, 21], ⟨235, true, (6997/20000)⟩⟩, ⟨.polynomial 43, [80, 24, 69], ⟨123, true, (299843/1000000)⟩⟩, ⟨.polynomial 44, [81, 24, 13], ⟨239, true, (9119/25000)⟩⟩, ⟨.polynomial 47, [77, 17, 62], ⟨259, true, (165009/500000)⟩⟩, ⟨.polynomial 101, [27, 76, 9], ⟨128, true, (49439/125000)⟩⟩]
def state37 : List Endpoint := [⟨128, true, (49439/125000)⟩, ⟨259, true, (165009/500000)⟩, ⟨239, true, (9119/25000)⟩, ⟨123, true, (299843/1000000)⟩, ⟨235, true, (6997/20000)⟩, ⟨89, true, (86581/200000)⟩, ⟨13, true, (81253/250000)⟩, ⟨356, false, (54997/125000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 49, [13, 72, 68], ⟨349, true, (384799/1000000)⟩⟩, ⟨.polynomial 89, [25, 73, 65], ⟨359, true, (328833/1000000)⟩⟩, ⟨.polynomial 52, [13, 45, 65], ⟨189, true, (65539/200000)⟩⟩, ⟨.polynomial 99, [39, 60], ⟨46, true, (110263/1000000)⟩⟩, ⟨.polynomial 102, [46, 11], ⟨345, true, (8271/62500)⟩⟩, ⟨.polynomial 100, [0], ⟨135, false, (54229/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 85, 93, 21, 45, 10], ⟨357, true, (2232/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [69, 86, 94, 22, 29, 28, 78], ⟨478, true, (99983/1000000)⟩⟩]
def state38 : List Endpoint := [⟨478, true, (99983/1000000)⟩, ⟨357, true, (2232/15625)⟩, ⟨135, false, (54229/62500)⟩, ⟨345, true, (8271/62500)⟩, ⟨46, true, (110263/1000000)⟩, ⟨189, true, (65539/200000)⟩, ⟨359, true, (328833/1000000)⟩, ⟨349, true, (384799/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [69, 85, 93, 98, 22, 42, 0], ⟨467, true, (149103/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [69, 35, 45, 97, 15, 38], ⟨16, true, (27983/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [70, 36, 46, 98, 68, 8], ⟨369, false, (383311/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [70, 84, 1, 99, 33, 86, 36], ⟨468, true, (20523/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [71, 85, 2, 100, 21, 84, 55], ⟨679, true, (104841/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [70, 54, 100, 27, 99, 44, 79], ⟨179, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [69, 87, 42, 98, 52, 13, 45], ⟨469, true, (188791/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [70, 88, 43, 99, 52, 47, 12], ⟨689, true, (391539/1000000)⟩⟩]
def state39 : List Endpoint := [⟨689, true, (391539/1000000)⟩, ⟨469, true, (188791/500000)⟩, ⟨179, true, (24393/200000)⟩, ⟨679, true, (104841/1000000)⟩, ⟨468, true, (20523/200000)⟩, ⟨369, false, (383311/1000000)⟩, ⟨16, true, (27983/200000)⟩, ⟨467, true, (149103/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [70, 58, 96, 97, 54, 17], ⟨269, true, (139431/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [70, 2, 0, 98, 100, 92, 49], ⟨368, true, (4969/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [71, 86, 37, 52, 101, 93, 50], ⟨378, true, (205083/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [70, 3, 2, 96, 54, 90, 89], ⟨456, true, (238317/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [71, 83, 39, 53, 55, 91, 90], ⟨457, true, (31879/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [68, 84, 93, 2, 24, 21, 41], ⟨127, true, (91287/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [69, 85, 94, 3, 24, 59], ⟨279, true, (72057/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [69, 90, 92, 2, 19, 59, 13], ⟨67, true, (9677/62500)⟩⟩]
def state40 : List Endpoint := [⟨67, true, (9677/62500)⟩, ⟨279, true, (72057/500000)⟩, ⟨127, true, (91287/500000)⟩, ⟨457, true, (31879/250000)⟩, ⟨456, true, (238317/1000000)⟩, ⟨378, true, (205083/1000000)⟩, ⟨368, true, (4969/40000)⟩, ⟨269, true, (139431/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨67, true, (9677/62500)⟩, ⟨279, true, (72057/500000)⟩, ⟨127, true, (91287/500000)⟩, ⟨457, true, (31879/250000)⟩, ⟨456, true, (238317/1000000)⟩, ⟨378, true, (205083/1000000)⟩, ⟨368, true, (4969/40000)⟩, ⟨269, true, (139431/1000000)⟩, ⟨689, true, (391539/1000000)⟩, ⟨179, true, (24393/200000)⟩, ⟨679, true, (104841/1000000)⟩, ⟨468, true, (20523/200000)⟩, ⟨369, false, (383311/1000000)⟩, ⟨16, true, (27983/200000)⟩, ⟨467, true, (149103/1000000)⟩, ⟨478, true, (99983/1000000)⟩, ⟨357, true, (2232/15625)⟩, ⟨135, false, (54229/62500)⟩, ⟨189, true, (65539/200000)⟩, ⟨235, true, (6997/20000)⟩, ⟨89, true, (86581/200000)⟩, ⟨25, true, (357909/1000000)⟩, ⟨79, true, (29497/200000)⟩, ⟨168, true, (188669/1000000)⟩, ⟨178, true, (14099/125000)⟩, ⟨578, true, (24957/200000)⟩, ⟨347, true, (198799/1000000)⟩, ⟨369, true, (66171/500000)⟩, ⟨346, true, (398/3125)⟩, ⟨18, true, (106053/500000)⟩, ⟨129, true, (30411/250000)⟩, ⟨248, true, (5487/50000)⟩, ⟨48, true, (5123/40000)⟩, ⟨59, true, (6199/50000)⟩, ⟨356, true, (3277/20000)⟩, ⟨15, true, (63831/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨358, false, (28657455653/55000000000)⟩, ⟨345, false, (17363788789/31250000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 28, 29, 32, 33, 34, 35, 36, 37, 40, 41, 42, 44, 45, 46, 47, 50, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [38, 59, 61, 3, 28, 34, 65], ⟨367, true, (110423/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [38, 10, 61, 62, 33, 30, 21], ⟨78, true, (197041/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [39, 11, 62, 63, 13, 25, 10], ⟨678, true, (169119/1000000)⟩⟩, ⟨.polynomial 90, [21, 42], ⟨139, true, (205447/1000000)⟩⟩, ⟨.polynomial 58, [3, 61], ⟨35, true, (710273/1000000)⟩⟩, ⟨.polynomial 59, [75, 15], ⟨249, true, (704691/1000000)⟩⟩, ⟨.polynomial 60, [76, 16], ⟨289, true, (704691/1000000)⟩⟩, ⟨.polynomial 62, [87, 20, 72], ⟨13, true, (65183/200000)⟩⟩]
def state41 : List Endpoint := [⟨13, true, (65183/200000)⟩, ⟨289, true, (704691/1000000)⟩, ⟨249, true, (704691/1000000)⟩, ⟨35, true, (710273/1000000)⟩, ⟨139, true, (205447/1000000)⟩, ⟨678, true, (169119/1000000)⟩, ⟨78, true, (197041/1000000)⟩, ⟨367, true, (110423/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 63, [88, 85, 14], ⟨38, true, (12409/40000)⟩⟩, ⟨.polynomial 64, [88, 9, 66], ⟨56, true, (10651/31250)⟩⟩, ⟨.polynomial 92, [89, 8, 35], ⟨58, true, (207413/500000)⟩⟩, ⟨.polynomial 93, [9, 33, 66], ⟨89, true, (218763/500000)⟩⟩, ⟨.polynomial 66, [88, 19, 39], ⟨239, true, (364773/1000000)⟩⟩, ⟨.polynomial 1, [86, 85, 17], ⟨245, true, (424317/1000000)⟩⟩, ⟨.polynomial 67, [87, 84, 28], ⟨247, true, (335103/1000000)⟩⟩, ⟨.polynomial 68, [86, 17, 74], ⟨125, true, (184287/500000)⟩⟩]
def state42 : List Endpoint := [⟨125, true, (184287/500000)⟩, ⟨247, true, (335103/1000000)⟩, ⟨245, true, (424317/1000000)⟩, ⟨239, true, (364773/1000000)⟩, ⟨89, true, (218763/500000)⟩, ⟨58, true, (207413/500000)⟩, ⟨56, true, (10651/31250)⟩, ⟨38, true, (12409/40000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 69, [87, 17, 72], ⟨259, true, (165057/500000)⟩⟩, ⟨.polynomial 70, [87, 86, 14], ⟨278, true, (355119/1000000)⟩⟩, ⟨.polynomial 71, [34, 82, 74], ⟨359, true, (20553/62500)⟩⟩, ⟨.polynomial 72, [24, 83, 74], ⟨389, true, (391083/1000000)⟩⟩, ⟨.polynomial 73, [23, 81, 79], ⟨145, true, (78379/250000)⟩⟩, ⟨.polynomial 74, [82, 81, 30], ⟨149, true, (61593/200000)⟩⟩, ⟨.polynomial 76, [46, 31, 77], ⟨189, true, (327757/1000000)⟩⟩, ⟨.polynomial 77, [15, 13, 103, 58, 75], ⟨16, true, (141049/1000000)⟩⟩]
def state43 : List Endpoint := [⟨16, true, (141049/1000000)⟩, ⟨189, true, (327757/1000000)⟩, ⟨149, true, (61593/200000)⟩, ⟨145, true, (78379/250000)⟩, ⟨389, true, (391083/1000000)⟩, ⟨359, true, (20553/62500)⟩, ⟨278, true, (355119/1000000)⟩, ⟨259, true, (165057/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 2, [19, 102, 16, 57, 74], ⟨15, true, (12843/100000)⟩⟩, ⟨.polynomial 3, [108, 18, 106, 55, 69], ⟨29, true, (14829/125000)⟩⟩, ⟨.polynomial 5, [100, 98, 99, 10, 72], ⟨126, true, (2849/25000)⟩⟩, ⟨.polynomial 6, [100, 10, 21, 99, 73], ⟨269, true, (139473/1000000)⟩⟩, ⟨.polynomial 8, [23, 93, 108, 94, 79], ⟨356, true, (16389/100000)⟩⟩, ⟨.polynomial 9, [60, 91, 23, 92, 75], ⟨489, true, (109771/1000000)⟩⟩, ⟨.polynomial 10, [98, 93, 97, 9, 72], ⟨148, true, (25171/200000)⟩⟩, ⟨.polynomial 80, [26, 102, 110, 50, 85], ⟨357, true, (71443/500000)⟩⟩]
def state44 : List Endpoint := [⟨357, true, (71443/500000)⟩, ⟨148, true, (25171/200000)⟩, ⟨489, true, (109771/1000000)⟩, ⟨356, true, (16389/100000)⟩, ⟨269, true, (139473/1000000)⟩, ⟨126, true, (2849/25000)⟩, ⟨29, true, (14829/125000)⟩, ⟨15, true, (12843/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 81, [27, 90, 7, 13, 49], ⟨59, true, (24961/200000)⟩⟩, ⟨.polynomial 12, [25, 11, 111, 101, 73], ⟨14, true, (102501/500000)⟩⟩, ⟨.polynomial 14, [25, 97, 23, 101, 75], ⟨48, true, (32353/250000)⟩⟩, ⟨.polynomial 15, [110, 5, 28, 102, 74], ⟨248, true, (4391/40000)⟩⟩, ⟨.polynomial 16, [10, 14, 114, 30, 84], ⟨129, true, (12173/100000)⟩⟩, ⟨.polynomial 17, [24, 92, 30, 101, 76], ⟨279, true, (28829/200000)⟩⟩, ⟨.polynomial 95, [15, 118, 26, 103, 116, 44, 50], ⟨18, true, (107907/500000)⟩⟩, ⟨.polynomial 84, [3, 66, 9, 115, 33, 45, 82], ⟨346, true, (128137/1000000)⟩⟩]
def state45 : List Endpoint := [⟨346, true, (128137/1000000)⟩, ⟨18, true, (107907/500000)⟩, ⟨279, true, (28829/200000)⟩, ⟨129, true, (12173/100000)⟩, ⟨248, true, (4391/40000)⟩, ⟨48, true, (32353/250000)⟩, ⟨14, true, (102501/500000)⟩, ⟨59, true, (24961/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨346, true, (128137/1000000)⟩, ⟨18, true, (107907/500000)⟩, ⟨279, true, (28829/200000)⟩, ⟨129, true, (12173/100000)⟩, ⟨248, true, (4391/40000)⟩, ⟨48, true, (32353/250000)⟩, ⟨14, true, (102501/500000)⟩, ⟨59, true, (24961/200000)⟩, ⟨357, true, (71443/500000)⟩, ⟨148, true, (25171/200000)⟩, ⟨489, true, (109771/1000000)⟩, ⟨356, true, (16389/100000)⟩, ⟨269, true, (139473/1000000)⟩, ⟨126, true, (2849/25000)⟩, ⟨15, true, (12843/100000)⟩, ⟨16, true, (141049/1000000)⟩, ⟨189, true, (327757/1000000)⟩, ⟨149, true, (61593/200000)⟩, ⟨389, true, (391083/1000000)⟩, ⟨278, true, (355119/1000000)⟩, ⟨247, true, (335103/1000000)⟩, ⟨245, true, (424317/1000000)⟩, ⟨239, true, (364773/1000000)⟩, ⟨56, true, (10651/31250)⟩, ⟨13, true, (65183/200000)⟩, ⟨289, true, (704691/1000000)⟩, ⟨249, true, (704691/1000000)⟩, ⟨35, true, (710273/1000000)⟩, ⟨139, true, (205447/1000000)⟩, ⟨78, true, (197041/1000000)⟩, ⟨67, true, (9677/62500)⟩, ⟨127, true, (91287/500000)⟩, ⟨457, true, (31879/250000)⟩, ⟨456, true, (238317/1000000)⟩, ⟨368, true, (4969/40000)⟩, ⟨689, true, (391539/1000000)⟩, ⟨179, true, (24393/200000)⟩, ⟨478, true, (99983/1000000)⟩, ⟨135, false, (54229/62500)⟩, ⟨25, true, (357909/1000000)⟩, ⟨347, true, (198799/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨358, false, (28657455653/55000000000)⟩, ⟨345, false, (17363788789/31250000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22, 25, 26, 27, 30, 32, 33, 34, 35, 36, 38, 40, 42, 43, 44, 46, 48, 49, 55, 57, 61, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 27, [16, 81, 25, 70, 3, 34, 49], ⟨369, true, (132543/1000000)⟩⟩, ⟨.polynomial 28, [40, 67, 77, 7, 85, 80, 44], ⟨27, true, (34441/200000)⟩⟩, ⟨.polynomial 32, [29, 68, 16, 42, 26, 34, 40], ⟨47, true, (76727/500000)⟩⟩, ⟨.polynomial 96, [83, 68, 21, 23, 25, 40, 51], ⟨347, true, (10053/50000)⟩⟩, ⟨.polynomial 85, [8, 65, 14, 80, 29, 36, 54], ⟨578, true, (25171/200000)⟩⟩, ⟨.polynomial 87, [9, 41, 15, 36, 30, 71, 55], ⟨178, true, (112947/1000000)⟩⟩, ⟨.polynomial 97, [30, 41, 34, 88, 89, 40, 61], ⟨168, true, (7637/40000)⟩⟩, ⟨.polynomial 88, [34, 43, 21, 76, 31, 68, 45], ⟨79, true, (148539/1000000)⟩⟩]
def state46 : List Endpoint := [⟨79, true, (148539/1000000)⟩, ⟨168, true, (7637/40000)⟩, ⟨178, true, (112947/1000000)⟩, ⟨578, true, (25171/200000)⟩, ⟨347, true, (10053/50000)⟩, ⟨47, true, (76727/500000)⟩, ⟨27, true, (34441/200000)⟩, ⟨369, true, (132543/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 37, [6, 92, 84], ⟨25, true, (71641/200000)⟩⟩, ⟨.polynomial 39, [66, 94, 32], ⟨356, false, (10947/25000)⟩⟩, ⟨.polynomial 40, [95, 25, 80], ⟨13, true, (327049/1000000)⟩⟩, ⟨.polynomial 98, [40, 3, 71], ⟨89, true, (21929/50000)⟩⟩, ⟨.polynomial 42, [93, 89, 23], ⟨235, true, (34989/100000)⟩⟩, ⟨.polynomial 43, [94, 26, 83], ⟨123, true, (7499/25000)⟩⟩, ⟨.polynomial 44, [95, 26, 13], ⟨239, true, (45627/125000)⟩⟩, ⟨.polynomial 47, [91, 17, 76], ⟨259, true, (66029/200000)⟩⟩]
def state47 : List Endpoint := [⟨259, true, (66029/200000)⟩, ⟨239, true, (45627/125000)⟩, ⟨123, true, (7499/25000)⟩, ⟨235, true, (34989/100000)⟩, ⟨89, true, (21929/50000)⟩, ⟨13, true, (327049/1000000)⟩, ⟨356, false, (10947/25000)⟩, ⟨25, true, (71641/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 101, [29, 90, 9], ⟨128, true, (79577/200000)⟩⟩, ⟨.polynomial 49, [13, 86, 82], ⟨349, true, (19353/50000)⟩⟩, ⟨.polynomial 89, [26, 87, 79], ⟨359, true, (164443/500000)⟩⟩, ⟨.polynomial 52, [13, 55, 79], ⟨189, true, (40989/125000)⟩⟩, ⟨.polynomial 99, [43, 74], ⟨46, true, (22189/200000)⟩⟩, ⟨.polynomial 102, [54, 11], ⟨345, true, (34077/250000)⟩⟩, ⟨.polynomial 100, [0], ⟨135, false, (215923/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [82, 99, 107, 21, 50, 10], ⟨357, true, (142891/1000000)⟩⟩]
def state48 : List Endpoint := [⟨357, true, (142891/1000000)⟩, ⟨135, false, (215923/250000)⟩, ⟨345, true, (34077/250000)⟩, ⟨46, true, (22189/200000)⟩, ⟨189, true, (40989/125000)⟩, ⟨359, true, (164443/500000)⟩, ⟨349, true, (19353/50000)⟩, ⟨128, true, (79577/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [83, 100, 108, 22, 29, 28, 92], ⟨478, true, (12521/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 99, 107, 112, 22, 45, 0], ⟨467, true, (37463/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [83, 37, 49, 111, 15, 40], ⟨16, true, (5663/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [84, 38, 50, 112, 82, 8], ⟨369, false, (381313/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [84, 98, 1, 113, 33, 100, 37], ⟨468, true, (20567/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [85, 99, 2, 114, 21, 98, 65], ⟨679, true, (104999/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [84, 62, 114, 27, 113, 47, 93], ⟨179, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [72, 93, 61, 115, 36, 99, 2], ⟨478, true, (25051/250000)⟩⟩]
def state49 : List Endpoint := [⟨478, true, (25051/250000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨679, true, (104999/1000000)⟩, ⟨468, true, (20567/200000)⟩, ⟨369, false, (381313/1000000)⟩, ⟨16, true, (5663/40000)⟩, ⟨467, true, (37463/250000)⟩, ⟨478, true, (12521/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [84, 102, 45, 113, 58, 14, 49], ⟨469, true, (189031/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [85, 103, 46, 114, 58, 51, 13], ⟨689, true, (196203/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [85, 67, 111, 112, 60, 18], ⟨269, true, (139477/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [85, 2, 0, 113, 115, 107, 53], ⟨368, true, (124637/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [86, 101, 38, 56, 116, 108, 54], ⟨378, true, (206999/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [85, 3, 2, 111, 58, 105, 104], ⟨456, true, (241377/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [86, 98, 40, 57, 59, 106, 105], ⟨457, true, (25633/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [83, 99, 108, 2, 25, 22, 42], ⟨127, true, (182973/1000000)⟩⟩]
def state50 : List Endpoint := [⟨127, true, (182973/1000000)⟩, ⟨457, true, (25633/200000)⟩, ⟨456, true, (241377/1000000)⟩, ⟨378, true, (206999/1000000)⟩, ⟨368, true, (124637/1000000)⟩, ⟨269, true, (139477/1000000)⟩, ⟨689, true, (196203/500000)⟩, ⟨469, true, (189031/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨127, true, (182973/1000000)⟩, ⟨457, true, (25633/200000)⟩, ⟨456, true, (241377/1000000)⟩, ⟨378, true, (206999/1000000)⟩, ⟨368, true, (124637/1000000)⟩, ⟨269, true, (139477/1000000)⟩, ⟨689, true, (196203/500000)⟩, ⟨478, true, (25051/250000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨679, true, (104999/1000000)⟩, ⟨468, true, (20567/200000)⟩, ⟨369, false, (381313/1000000)⟩, ⟨16, true, (5663/40000)⟩, ⟨467, true, (37463/250000)⟩, ⟨357, true, (142891/1000000)⟩, ⟨135, false, (215923/250000)⟩, ⟨46, true, (22189/200000)⟩, ⟨189, true, (40989/125000)⟩, ⟨239, true, (45627/125000)⟩, ⟨235, true, (34989/100000)⟩, ⟨89, true, (21929/50000)⟩, ⟨25, true, (71641/200000)⟩, ⟨79, true, (148539/1000000)⟩, ⟨168, true, (7637/40000)⟩, ⟨178, true, (112947/1000000)⟩, ⟨578, true, (25171/200000)⟩, ⟨347, true, (10053/50000)⟩, ⟨369, true, (132543/1000000)⟩, ⟨346, true, (128137/1000000)⟩, ⟨18, true, (107907/500000)⟩, ⟨129, true, (12173/100000)⟩, ⟨248, true, (4391/40000)⟩, ⟨48, true, (32353/250000)⟩, ⟨59, true, (24961/200000)⟩, ⟨356, true, (16389/100000)⟩, ⟨15, true, (12843/100000)⟩, ⟨56, true, (10651/31250)⟩, ⟨289, true, (704691/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨358, false, (28657455653/55000000000)⟩, ⟨345, false, (17363788789/31250000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 25, 27, 28, 31, 32, 33, 34, 35, 36, 39, 40, 41, 43, 44, 45, 47, 51, 54, 63, 65, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [41, 57, 66, 3, 18, 37], ⟨279, true, (144177/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [41, 62, 64, 2, 17, 37, 13], ⟨67, true, (78003/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [42, 63, 65, 3, 30, 36, 69], ⟨367, true, (55279/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [42, 11, 65, 66, 35, 32, 23], ⟨78, true, (12473/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [43, 12, 66, 67, 14, 27, 10], ⟨678, true, (33963/200000)⟩⟩, ⟨.polynomial 90, [22, 46], ⟨139, true, (205583/1000000)⟩⟩, ⟨.polynomial 58, [3, 65], ⟨35, true, (88801/125000)⟩⟩, ⟨.polynomial 59, [79, 16], ⟨249, true, (704849/1000000)⟩⟩]
def state51 : List Endpoint := [⟨249, true, (704849/1000000)⟩, ⟨35, true, (88801/125000)⟩, ⟨139, true, (205583/1000000)⟩, ⟨678, true, (33963/200000)⟩, ⟨78, true, (12473/62500)⟩, ⟨367, true, (55279/500000)⟩, ⟨67, true, (78003/500000)⟩, ⟨279, true, (144177/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 60, [80, 17], ⟨289, true, (704849/1000000)⟩⟩, ⟨.polynomial 62, [91, 21, 76], ⟨13, true, (13103/40000)⟩⟩, ⟨.polynomial 63, [92, 89, 14], ⟨38, true, (310637/1000000)⟩⟩, ⟨.polynomial 64, [92, 9, 70], ⟨56, true, (171003/500000)⟩⟩, ⟨.polynomial 92, [93, 8, 37], ⟨58, true, (418423/1000000)⟩⟩, ⟨.polynomial 93, [9, 35, 70], ⟨89, true, (441107/1000000)⟩⟩, ⟨.polynomial 66, [92, 19, 41], ⟨239, true, (18251/50000)⟩⟩, ⟨.polynomial 1, [90, 89, 17], ⟨245, true, (427377/1000000)⟩⟩]
def state52 : List Endpoint := [⟨245, true, (427377/1000000)⟩, ⟨239, true, (18251/50000)⟩, ⟨89, true, (441107/1000000)⟩, ⟨58, true, (418423/1000000)⟩, ⟨56, true, (171003/500000)⟩, ⟨38, true, (310637/1000000)⟩, ⟨13, true, (13103/40000)⟩, ⟨289, true, (704849/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 67, [91, 88, 29], ⟨247, true, (83963/250000)⟩⟩, ⟨.polynomial 68, [90, 17, 78], ⟨125, true, (368973/1000000)⟩⟩, ⟨.polynomial 69, [91, 17, 76], ⟨259, true, (330177/1000000)⟩⟩, ⟨.polynomial 70, [91, 90, 14], ⟨278, true, (71163/200000)⟩⟩, ⟨.polynomial 71, [34, 86, 78], ⟨359, true, (328891/1000000)⟩⟩, ⟨.polynomial 72, [24, 87, 78], ⟨389, true, (392999/1000000)⟩⟩, ⟨.polynomial 73, [23, 85, 83], ⟨145, true, (62833/200000)⟩⟩, ⟨.polynomial 74, [86, 85, 31], ⟨149, true, (307973/1000000)⟩⟩]
def state53 : List Endpoint := [⟨149, true, (307973/1000000)⟩, ⟨145, true, (62833/200000)⟩, ⟨389, true, (392999/1000000)⟩, ⟨359, true, (328891/1000000)⟩, ⟨278, true, (71163/200000)⟩, ⟨259, true, (330177/1000000)⟩, ⟨125, true, (368973/1000000)⟩, ⟨247, true, (83963/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 76, [48, 32, 81], ⟨189, true, (4099/12500)⟩⟩, ⟨.polynomial 77, [15, 13, 107, 60, 79], ⟨16, true, (142221/1000000)⟩⟩, ⟨.polynomial 2, [19, 106, 16, 59, 78], ⟨15, true, (129019/1000000)⟩⟩, ⟨.polynomial 3, [112, 18, 110, 57, 73], ⟨29, true, (59339/500000)⟩⟩, ⟨.polynomial 5, [104, 102, 103, 10, 76], ⟨126, true, (57007/500000)⟩⟩, ⟨.polynomial 6, [104, 10, 21, 103, 77], ⟨269, true, (139503/1000000)⟩⟩, ⟨.polynomial 8, [23, 97, 112, 98, 83], ⟨356, true, (16391/100000)⟩⟩, ⟨.polynomial 9, [62, 95, 23, 96, 79], ⟨489, true, (109797/1000000)⟩⟩]
def state54 : List Endpoint := [⟨489, true, (109797/1000000)⟩, ⟨356, true, (16391/100000)⟩, ⟨269, true, (139503/1000000)⟩, ⟨126, true, (57007/500000)⟩, ⟨29, true, (59339/500000)⟩, ⟨15, true, (129019/1000000)⟩, ⟨16, true, (142221/1000000)⟩, ⟨189, true, (4099/12500)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 10, [102, 97, 101, 9, 76], ⟨148, true, (31491/250000)⟩⟩, ⟨.polynomial 80, [26, 106, 114, 52, 89], ⟨357, true, (142909/1000000)⟩⟩, ⟨.polynomial 81, [27, 94, 7, 13, 49], ⟨59, true, (15703/125000)⟩⟩, ⟨.polynomial 12, [25, 11, 115, 105, 77], ⟨14, true, (51437/250000)⟩⟩, ⟨.polynomial 14, [25, 101, 23, 105, 79], ⟨48, true, (8133/62500)⟩⟩, ⟨.polynomial 15, [114, 5, 28, 106, 78], ⟨248, true, (549/5000)⟩⟩, ⟨.polynomial 16, [10, 14, 118, 30, 88], ⟨129, true, (24353/200000)⟩⟩, ⟨.polynomial 17, [24, 96, 30, 105, 80], ⟨279, true, (144199/1000000)⟩⟩]
def state55 : List Endpoint := [⟨279, true, (144199/1000000)⟩, ⟨129, true, (24353/200000)⟩, ⟨248, true, (549/5000)⟩, ⟨48, true, (8133/62500)⟩, ⟨14, true, (51437/250000)⟩, ⟨59, true, (15703/125000)⟩, ⟨357, true, (142909/1000000)⟩, ⟨148, true, (31491/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨279, true, (144199/1000000)⟩, ⟨129, true, (24353/200000)⟩, ⟨248, true, (549/5000)⟩, ⟨48, true, (8133/62500)⟩, ⟨14, true, (51437/250000)⟩, ⟨59, true, (15703/125000)⟩, ⟨357, true, (142909/1000000)⟩, ⟨148, true, (31491/250000)⟩, ⟨489, true, (109797/1000000)⟩, ⟨356, true, (16391/100000)⟩, ⟨269, true, (139503/1000000)⟩, ⟨126, true, (57007/500000)⟩, ⟨15, true, (129019/1000000)⟩, ⟨16, true, (142221/1000000)⟩, ⟨189, true, (4099/12500)⟩, ⟨149, true, (307973/1000000)⟩, ⟨389, true, (392999/1000000)⟩, ⟨278, true, (71163/200000)⟩, ⟨247, true, (83963/250000)⟩, ⟨245, true, (427377/1000000)⟩, ⟨239, true, (18251/50000)⟩, ⟨89, true, (441107/1000000)⟩, ⟨56, true, (171003/500000)⟩, ⟨13, true, (13103/40000)⟩, ⟨289, true, (704849/1000000)⟩, ⟨249, true, (704849/1000000)⟩, ⟨35, true, (88801/125000)⟩, ⟨139, true, (205583/1000000)⟩, ⟨78, true, (12473/62500)⟩, ⟨67, true, (78003/500000)⟩, ⟨127, true, (182973/1000000)⟩, ⟨457, true, (25633/200000)⟩, ⟨456, true, (241377/1000000)⟩, ⟨368, true, (124637/1000000)⟩, ⟨689, true, (196203/500000)⟩, ⟨478, true, (25051/250000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨369, false, (381313/1000000)⟩, ⟨135, false, (215923/250000)⟩, ⟨25, true, (71641/200000)⟩, ⟨347, true, (10053/50000)⟩, ⟨369, true, (132543/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨358, false, (28657455653/55000000000)⟩, ⟨345, false, (17363788789/31250000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20, 23, 24, 25, 26, 28, 30, 31, 32, 33, 34, 36, 38, 40, 41, 42, 44, 46, 47, 48, 51, 55, 61, 66, 67, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 95, [14, 86, 21, 71, 84, 33, 37], ⟨18, true, (217959/1000000)⟩⟩, ⟨.polynomial 84, [3, 42, 9, 83, 26, 34, 50], ⟨346, true, (128523/1000000)⟩⟩, ⟨.polynomial 27, [16, 84, 26, 73, 3, 35, 52], ⟨369, true, (132643/1000000)⟩⟩, ⟨.polynomial 28, [42, 70, 80, 7, 88, 83, 47], ⟨27, true, (172377/1000000)⟩⟩, ⟨.polynomial 32, [30, 71, 16, 44, 27, 35, 42], ⟨47, true, (77569/500000)⟩⟩, ⟨.polynomial 96, [86, 71, 21, 23, 25, 40, 54], ⟨347, true, (202249/1000000)⟩⟩, ⟨.polynomial 85, [8, 68, 14, 83, 30, 37, 57], ⟨578, true, (63203/500000)⟩⟩, ⟨.polynomial 87, [9, 43, 15, 37, 31, 74, 58], ⟨178, true, (113023/1000000)⟩⟩]
def state56 : List Endpoint := [⟨178, true, (113023/1000000)⟩, ⟨578, true, (63203/500000)⟩, ⟨347, true, (202249/1000000)⟩, ⟨47, true, (77569/500000)⟩, ⟨27, true, (172377/1000000)⟩, ⟨369, true, (132643/1000000)⟩, ⟨346, true, (128523/1000000)⟩, ⟨18, true, (217959/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 97, [31, 42, 35, 91, 92, 41, 64], ⟨168, true, (192113/1000000)⟩⟩, ⟨.polynomial 88, [35, 45, 21, 79, 32, 71, 47], ⟨79, true, (14949/100000)⟩⟩, ⟨.polynomial 37, [6, 95, 87], ⟨25, true, (358377/1000000)⟩⟩, ⟨.polynomial 39, [69, 97, 33], ⟨356, false, (218353/500000)⟩⟩, ⟨.polynomial 40, [98, 25, 83], ⟨13, true, (328221/1000000)⟩⟩, ⟨.polynomial 98, [41, 3, 74], ⟨89, true, (221029/500000)⟩⟩, ⟨.polynomial 42, [96, 92, 23], ⟨235, true, (34991/100000)⟩⟩, ⟨.polynomial 43, [97, 26, 86], ⟨123, true, (150007/500000)⟩⟩]
def state57 : List Endpoint := [⟨123, true, (150007/500000)⟩, ⟨235, true, (34991/100000)⟩, ⟨89, true, (221029/500000)⟩, ⟨13, true, (328221/1000000)⟩, ⟨356, false, (218353/500000)⟩, ⟨25, true, (358377/1000000)⟩, ⟨79, true, (14949/100000)⟩, ⟨168, true, (192113/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 44, [98, 26, 13], ⟨239, true, (182573/500000)⟩⟩, ⟨.polynomial 47, [94, 17, 79], ⟨259, true, (330199/1000000)⟩⟩, ⟨.polynomial 101, [29, 93, 9], ⟨128, true, (399127/1000000)⟩⟩, ⟨.polynomial 49, [13, 89, 85], ⟨349, true, (388249/1000000)⟩⟩, ⟨.polynomial 89, [26, 90, 82], ⟨359, true, (328909/1000000)⟩⟩, ⟨.polynomial 52, [13, 57, 82], ⟨189, true, (81999/250000)⟩⟩, ⟨.polynomial 99, [44, 77], ⟨46, true, (111327/1000000)⟩⟩, ⟨.polynomial 102, [55, 11], ⟨345, true, (4323/31250)⟩⟩]
def state58 : List Endpoint := [⟨345, true, (4323/31250)⟩, ⟨46, true, (111327/1000000)⟩, ⟨189, true, (81999/250000)⟩, ⟨359, true, (328909/1000000)⟩, ⟨349, true, (388249/1000000)⟩, ⟨128, true, (399127/1000000)⟩, ⟨259, true, (330199/1000000)⟩, ⟨239, true, (182573/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 100, [0], ⟨135, false, (26927/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [85, 102, 110, 21, 51, 10], ⟨357, true, (2233/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [86, 103, 111, 22, 29, 28, 95], ⟨478, true, (25067/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 102, 110, 115, 22, 45, 0], ⟨467, true, (150337/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [86, 37, 50, 114, 15, 40], ⟨16, true, (71269/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [87, 38, 51, 115, 85, 8], ⟨369, false, (190097/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [87, 101, 1, 116, 33, 103, 37], ⟨468, true, (12869/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [88, 102, 2, 117, 21, 101, 67], ⟨679, true, (21027/200000)⟩⟩]
def state59 : List Endpoint := [⟨679, true, (21027/200000)⟩, ⟨468, true, (12869/125000)⟩, ⟨369, false, (190097/500000)⟩, ⟨16, true, (71269/500000)⟩, ⟨467, true, (150337/1000000)⟩, ⟨478, true, (25067/250000)⟩, ⟨357, true, (2233/15625)⟩, ⟨135, false, (26927/31250)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [87, 63, 117, 27, 116, 47, 96], ⟨179, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [75, 96, 62, 118, 36, 102, 2], ⟨478, true, (50167/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [87, 105, 45, 116, 59, 14, 49], ⟨469, true, (5911/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [88, 106, 46, 117, 59, 51, 13], ⟨689, true, (49103/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [88, 68, 114, 115, 61, 18], ⟨269, true, (69753/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [88, 2, 0, 116, 118, 110, 53], ⟨368, true, (124841/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [89, 104, 38, 56, 119, 111, 54], ⟨378, true, (51997/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [88, 3, 2, 114, 58, 108, 107], ⟨456, true, (242907/1000000)⟩⟩]
def state60 : List Endpoint := [⟨456, true, (242907/1000000)⟩, ⟨378, true, (51997/250000)⟩, ⟨368, true, (124841/1000000)⟩, ⟨269, true, (69753/500000)⟩, ⟨689, true, (49103/125000)⟩, ⟨469, true, (5911/15625)⟩, ⟨478, true, (50167/500000)⟩, ⟨179, true, (60987/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨456, true, (242907/1000000)⟩, ⟨378, true, (51997/250000)⟩, ⟨368, true, (124841/1000000)⟩, ⟨269, true, (69753/500000)⟩, ⟨689, true, (49103/125000)⟩, ⟨478, true, (50167/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨679, true, (21027/200000)⟩, ⟨468, true, (12869/125000)⟩, ⟨369, false, (190097/500000)⟩, ⟨16, true, (71269/500000)⟩, ⟨467, true, (150337/1000000)⟩, ⟨357, true, (2233/15625)⟩, ⟨135, false, (26927/31250)⟩, ⟨46, true, (111327/1000000)⟩, ⟨189, true, (81999/250000)⟩, ⟨128, true, (399127/1000000)⟩, ⟨239, true, (182573/500000)⟩, ⟨123, true, (150007/500000)⟩, ⟨89, true, (221029/500000)⟩, ⟨25, true, (358377/1000000)⟩, ⟨79, true, (14949/100000)⟩, ⟨168, true, (192113/1000000)⟩, ⟨178, true, (113023/1000000)⟩, ⟨578, true, (63203/500000)⟩, ⟨347, true, (202249/1000000)⟩, ⟨369, true, (132643/1000000)⟩, ⟨346, true, (128523/1000000)⟩, ⟨18, true, (217959/1000000)⟩, ⟨279, true, (144199/1000000)⟩, ⟨129, true, (24353/200000)⟩, ⟨248, true, (549/5000)⟩, ⟨48, true, (8133/62500)⟩, ⟨59, true, (15703/125000)⟩, ⟨356, true, (16391/100000)⟩, ⟨15, true, (129019/1000000)⟩, ⟨278, true, (71163/200000)⟩, ⟨245, true, (427377/1000000)⟩, ⟨56, true, (171003/500000)⟩, ⟨289, true, (704849/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨358, false, (28657455653/55000000000)⟩, ⟨345, false, (17363788789/31250000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 21, 23, 24, 26, 29, 30, 31, 32, 33, 34, 37, 38, 39, 40, 41, 42, 43, 45, 49, 52, 57, 59, 62, 64, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [47, 59, 29, 36, 37, 67, 66], ⟨457, true, (12849/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [44, 60, 69, 2, 19, 17, 31], ⟨127, true, (183173/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [45, 61, 70, 3, 19, 41], ⟨279, true, (18027/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [45, 66, 68, 2, 17, 41, 13], ⟨67, true, (156669/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [46, 67, 69, 3, 31, 38, 73], ⟨367, true, (177/1600)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [46, 11, 69, 70, 37, 33, 24], ⟨78, true, (50257/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [47, 12, 70, 71, 14, 28, 10], ⟨678, true, (6807/40000)⟩⟩, ⟨.polynomial 90, [22, 50], ⟨139, true, (41127/200000)⟩⟩]
def state61 : List Endpoint := [⟨139, true, (41127/200000)⟩, ⟨678, true, (6807/40000)⟩, ⟨78, true, (50257/250000)⟩, ⟨367, true, (177/1600)⟩, ⟨67, true, (156669/1000000)⟩, ⟨279, true, (18027/125000)⟩, ⟨127, true, (183173/1000000)⟩, ⟨457, true, (12849/100000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 58, [3, 69], ⟨35, true, (28419/40000)⟩⟩, ⟨.polynomial 59, [83, 16], ⟨249, true, (140997/200000)⟩⟩, ⟨.polynomial 60, [84, 17], ⟨289, true, (140997/200000)⟩⟩, ⟨.polynomial 62, [95, 21, 80], ⟨13, true, (164269/500000)⟩⟩, ⟨.polynomial 63, [96, 93, 14], ⟨38, true, (310841/1000000)⟩⟩, ⟨.polynomial 64, [96, 9, 74], ⟨56, true, (342669/1000000)⟩⟩, ⟨.polynomial 92, [97, 8, 38], ⟨58, true, (210217/500000)⟩⟩, ⟨.polynomial 93, [9, 36, 74], ⟨89, true, (221759/500000)⟩⟩]
def state62 : List Endpoint := [⟨89, true, (221759/500000)⟩, ⟨58, true, (210217/500000)⟩, ⟨56, true, (342669/1000000)⟩, ⟨38, true, (310841/1000000)⟩, ⟨13, true, (164269/500000)⟩, ⟨289, true, (140997/200000)⟩, ⟨249, true, (140997/200000)⟩, ⟨35, true, (28419/40000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 66, [96, 19, 42], ⟨239, true, (365149/1000000)⟩⟩, ⟨.polynomial 1, [94, 93, 17], ⟨245, true, (428907/1000000)⟩⟩, ⟨.polynomial 67, [95, 92, 29], ⟨247, true, (336337/1000000)⟩⟩, ⟨.polynomial 68, [94, 17, 82], ⟨125, true, (369173/1000000)⟩⟩, ⟨.polynomial 69, [95, 17, 80], ⟨259, true, (41277/125000)⟩⟩, ⟨.polynomial 70, [95, 94, 14], ⟨278, true, (14247/40000)⟩⟩, ⟨.polynomial 71, [34, 90, 82], ⟨359, true, (20557/62500)⟩⟩, ⟨.polynomial 72, [24, 91, 82], ⟨389, true, (98497/250000)⟩⟩]
def state63 : List Endpoint := [⟨389, true, (98497/250000)⟩, ⟨359, true, (20557/62500)⟩, ⟨278, true, (14247/40000)⟩, ⟨259, true, (41277/125000)⟩, ⟨125, true, (369173/1000000)⟩, ⟨247, true, (336337/1000000)⟩, ⟨245, true, (428907/1000000)⟩, ⟨239, true, (365149/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 73, [23, 89, 87], ⟨145, true, (31449/100000)⟩⟩, ⟨.polynomial 74, [90, 89, 31], ⟨149, true, (153987/500000)⟩⟩, ⟨.polynomial 76, [49, 32, 85], ⟨189, true, (327997/1000000)⟩⟩, ⟨.polynomial 77, [15, 13, 111, 62, 83], ⟨16, true, (2233/15625)⟩⟩, ⟨.polynomial 2, [19, 110, 16, 61, 82], ⟨15, true, (16187/125000)⟩⟩, ⟨.polynomial 3, [116, 18, 114, 59, 77], ⟨29, true, (23741/200000)⟩⟩, ⟨.polynomial 5, [108, 106, 107, 10, 80], ⟨126, true, (114041/1000000)⟩⟩, ⟨.polynomial 6, [108, 10, 21, 107, 81], ⟨269, true, (139527/1000000)⟩⟩]
def state64 : List Endpoint := [⟨269, true, (139527/1000000)⟩, ⟨126, true, (114041/1000000)⟩, ⟨29, true, (23741/200000)⟩, ⟨15, true, (16187/125000)⟩, ⟨16, true, (2233/15625)⟩, ⟨189, true, (327997/1000000)⟩, ⟨149, true, (153987/500000)⟩, ⟨145, true, (31449/100000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨269, true, (139527/1000000)⟩, ⟨126, true, (114041/1000000)⟩, ⟨29, true, (23741/200000)⟩, ⟨15, true, (16187/125000)⟩, ⟨16, true, (2233/15625)⟩, ⟨189, true, (327997/1000000)⟩, ⟨149, true, (153987/500000)⟩, ⟨145, true, (31449/100000)⟩, ⟨389, true, (98497/250000)⟩, ⟨359, true, (20557/62500)⟩, ⟨278, true, (14247/40000)⟩, ⟨247, true, (336337/1000000)⟩, ⟨245, true, (428907/1000000)⟩, ⟨239, true, (365149/1000000)⟩, ⟨89, true, (221759/500000)⟩, ⟨58, true, (210217/500000)⟩, ⟨56, true, (342669/1000000)⟩, ⟨38, true, (310841/1000000)⟩, ⟨13, true, (164269/500000)⟩, ⟨289, true, (140997/200000)⟩, ⟨249, true, (140997/200000)⟩, ⟨35, true, (28419/40000)⟩, ⟨139, true, (41127/200000)⟩, ⟨78, true, (50257/250000)⟩, ⟨67, true, (156669/1000000)⟩, ⟨127, true, (183173/1000000)⟩, ⟨457, true, (12849/100000)⟩, ⟨456, true, (242907/1000000)⟩, ⟨368, true, (124841/1000000)⟩, ⟨689, true, (49103/125000)⟩, ⟨478, true, (50167/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨369, false, (190097/500000)⟩, ⟨135, false, (26927/31250)⟩, ⟨25, true, (358377/1000000)⟩, ⟨347, true, (202249/1000000)⟩, ⟨369, true, (132643/1000000)⟩, ⟨248, true, (549/5000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨358, false, (28657455653/55000000000)⟩, ⟨345, false, (17363788789/31250000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 31, 32, 34, 36, 37, 38, 41, 45, 52, 57, 58, 63, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 8, [21, 67, 82, 68, 53], ⟨356, true, (163919/1000000)⟩⟩, ⟨.polynomial 9, [38, 65, 21, 66, 49], ⟨489, true, (54909/500000)⟩⟩, ⟨.polynomial 10, [72, 67, 71, 9, 46], ⟨148, true, (63009/500000)⟩⟩, ⟨.polynomial 81, [24, 63, 6, 12, 36], ⟨59, true, (3941/31250)⟩⟩, ⟨.polynomial 12, [22, 10, 84, 74, 46], ⟨14, true, (206179/1000000)⟩⟩, ⟨.polynomial 14, [22, 70, 20, 74, 48], ⟨48, true, (130523/1000000)⟩⟩, ⟨.polynomial 15, [83, 4, 25, 75, 47], ⟨248, true, (109821/1000000)⟩⟩, ⟨.polynomial 16, [9, 13, 87, 27, 57], ⟨129, true, (12179/100000)⟩⟩]
def state65 : List Endpoint := [⟨129, true, (12179/100000)⟩, ⟨248, true, (109821/1000000)⟩, ⟨48, true, (130523/1000000)⟩, ⟨14, true, (206179/1000000)⟩, ⟨59, true, (3941/31250)⟩, ⟨148, true, (63009/500000)⟩, ⟨489, true, (54909/500000)⟩, ⟨356, true, (163919/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 17, [21, 65, 27, 74, 49], ⟨279, true, (28847/200000)⟩⟩, ⟨.polynomial 95, [14, 91, 23, 76, 89, 37, 41], ⟨18, true, (219259/1000000)⟩⟩, ⟨.polynomial 84, [3, 46, 8, 88, 30, 38, 55], ⟨346, true, (32181/250000)⟩⟩, ⟨.polynomial 27, [16, 89, 30, 78, 3, 39, 57], ⟨369, true, (1327/10000)⟩⟩, ⟨.polynomial 28, [46, 75, 85, 7, 93, 88, 52], ⟨27, true, (172477/1000000)⟩⟩, ⟨.polynomial 32, [34, 76, 16, 48, 31, 39, 46], ⟨47, true, (39017/250000)⟩⟩, ⟨.polynomial 96, [91, 76, 22, 25, 27, 44, 59], ⟨347, true, (40583/200000)⟩⟩, ⟨.polynomial 85, [8, 73, 13, 88, 34, 41, 62], ⟨578, true, (31673/250000)⟩⟩]
def state66 : List Endpoint := [⟨578, true, (31673/250000)⟩, ⟨347, true, (40583/200000)⟩, ⟨47, true, (39017/250000)⟩, ⟨27, true, (172477/1000000)⟩, ⟨369, true, (1327/10000)⟩, ⟨346, true, (32181/250000)⟩, ⟨18, true, (219259/1000000)⟩, ⟨279, true, (28847/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 87, [9, 47, 14, 41, 35, 79, 63], ⟨178, true, (11307/100000)⟩⟩, ⟨.polynomial 97, [35, 46, 39, 96, 97, 45, 69], ⟨168, true, (48191/250000)⟩⟩, ⟨.polynomial 88, [39, 49, 21, 84, 36, 76, 51], ⟨79, true, (18751/125000)⟩⟩, ⟨.polynomial 39, [73, 101, 35], ⟨356, false, (436043/1000000)⟩⟩, ⟨.polynomial 40, [102, 24, 87], ⟨13, true, (20557/62500)⟩⟩, ⟨.polynomial 98, [44, 2, 78], ⟨89, true, (111009/250000)⟩⟩, ⟨.polynomial 42, [100, 96, 21], ⟨235, true, (349919/1000000)⟩⟩, ⟨.polynomial 43, [101, 24, 90], ⟨123, true, (300041/1000000)⟩⟩]
def state67 : List Endpoint := [⟨123, true, (300041/1000000)⟩, ⟨235, true, (349919/1000000)⟩, ⟨89, true, (111009/250000)⟩, ⟨13, true, (20557/62500)⟩, ⟨356, false, (436043/1000000)⟩, ⟨79, true, (18751/125000)⟩, ⟨168, true, (48191/250000)⟩, ⟨178, true, (11307/100000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 44, [102, 24, 12], ⟨239, true, (365227/1000000)⟩⟩, ⟨.polynomial 47, [98, 16, 83], ⟨259, true, (66047/200000)⟩⟩, ⟨.polynomial 101, [27, 97, 8], ⟨128, true, (79961/200000)⟩⟩, ⟨.polynomial 49, [12, 93, 89], ⟨349, true, (77783/200000)⟩⟩, ⟨.polynomial 52, [11, 59, 85], ⟨189, true, (82011/250000)⟩⟩, ⟨.polynomial 99, [45, 80], ⟨46, true, (111543/1000000)⟩⟩, ⟨.polynomial 102, [57, 10], ⟨345, true, (13937/100000)⟩⟩, ⟨.polynomial 100, [0], ⟨135, false, (86063/100000)⟩⟩]
def state68 : List Endpoint := [⟨135, false, (86063/100000)⟩, ⟨345, true, (13937/100000)⟩, ⟨46, true, (111543/1000000)⟩, ⟨189, true, (82011/250000)⟩, ⟨349, true, (77783/200000)⟩, ⟨128, true, (79961/200000)⟩, ⟨259, true, (66047/200000)⟩, ⟨239, true, (365227/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [88, 105, 113, 19, 53, 9], ⟨357, true, (71461/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [88, 104, 112, 117, 19, 44, 63], ⟨467, true, (4707/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [88, 33, 50, 116, 13, 37], ⟨16, true, (14311/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [88, 102, 0, 117, 29, 104, 32], ⟨468, true, (12877/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [89, 103, 1, 118, 17, 102, 67], ⟨679, true, (105209/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [75, 96, 61, 118, 31, 102, 1], ⟨478, true, (20081/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [87, 105, 39, 116, 58, 10, 44], ⟨469, true, (378443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [88, 106, 40, 117, 58, 47, 10], ⟨689, true, (393051/1000000)⟩⟩]
def state69 : List Endpoint := [⟨689, true, (393051/1000000)⟩, ⟨469, true, (378443/1000000)⟩, ⟨478, true, (20081/200000)⟩, ⟨679, true, (105209/1000000)⟩, ⟨468, true, (12877/125000)⟩, ⟨16, true, (14311/100000)⟩, ⟨467, true, (4707/31250)⟩, ⟨357, true, (71461/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨689, true, (393051/1000000)⟩, ⟨469, true, (378443/1000000)⟩, ⟨478, true, (20081/200000)⟩, ⟨679, true, (105209/1000000)⟩, ⟨468, true, (12877/125000)⟩, ⟨16, true, (14311/100000)⟩, ⟨467, true, (4707/31250)⟩, ⟨357, true, (71461/500000)⟩, ⟨135, false, (86063/100000)⟩, ⟨46, true, (111543/1000000)⟩, ⟨189, true, (82011/250000)⟩, ⟨128, true, (79961/200000)⟩, ⟨259, true, (66047/200000)⟩, ⟨239, true, (365227/1000000)⟩, ⟨123, true, (300041/1000000)⟩, ⟨89, true, (111009/250000)⟩, ⟨168, true, (48191/250000)⟩, ⟨578, true, (31673/250000)⟩, ⟨347, true, (40583/200000)⟩, ⟨369, true, (1327/10000)⟩, ⟨346, true, (32181/250000)⟩, ⟨18, true, (219259/1000000)⟩, ⟨279, true, (28847/200000)⟩, ⟨129, true, (12179/100000)⟩, ⟨248, true, (109821/1000000)⟩, ⟨48, true, (130523/1000000)⟩, ⟨59, true, (3941/31250)⟩, ⟨356, true, (163919/1000000)⟩, ⟨15, true, (16187/125000)⟩, ⟨149, true, (153987/500000)⟩, ⟨389, true, (98497/250000)⟩, ⟨278, true, (14247/40000)⟩, ⟨247, true, (336337/1000000)⟩, ⟨245, true, (428907/1000000)⟩, ⟨56, true, (342669/1000000)⟩, ⟨289, true, (140997/200000)⟩, ⟨249, true, (140997/200000)⟩, ⟨456, true, (242907/1000000)⟩, ⟨179, true, (60987/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (28657455653/55000000000)⟩, ⟨345, false, (17363788789/31250000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 18, 22, 24, 25, 28, 29, 30, 31, 32, 33, 34, 36, 39, 43, 46, 48, 50, 51, 52, 56, 59, 60, 67, 71, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [48, 37, 74, 75, 36, 12], ⟨269, true, (139529/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [48, 2, 0, 76, 78, 70, 31], ⟨368, true, (62473/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [49, 64, 24, 34, 79, 71, 32], ⟨378, true, (104267/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [48, 3, 2, 74, 36, 68, 67], ⟨456, true, (1523/6250)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [49, 61, 26, 35, 37, 69, 68], ⟨457, true, (32163/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [47, 62, 71, 2, 19, 16, 28], ⟨127, true, (91643/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [48, 63, 72, 3, 19, 41], ⟨279, true, (28849/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [48, 68, 70, 2, 16, 41, 12], ⟨67, true, (3141/20000)⟩⟩]
def state70 : List Endpoint := [⟨67, true, (3141/20000)⟩, ⟨279, true, (28849/200000)⟩, ⟨127, true, (91643/500000)⟩, ⟨457, true, (32163/250000)⟩, ⟨456, true, (1523/6250)⟩, ⟨378, true, (104267/500000)⟩, ⟨368, true, (62473/500000)⟩, ⟨269, true, (139529/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [49, 69, 71, 3, 28, 35, 75], ⟨367, true, (5533/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [49, 47, 71, 72, 34, 30, 24], ⟨78, true, (25233/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [50, 48, 72, 73, 14, 26, 10], ⟨678, true, (42593/250000)⟩⟩, ⟨.polynomial 90, [21, 53], ⟨139, true, (41133/200000)⟩⟩, ⟨.polynomial 58, [3, 71], ⟨35, true, (71051/100000)⟩⟩, ⟨.polynomial 59, [85, 16], ⟨249, true, (705059/1000000)⟩⟩, ⟨.polynomial 60, [86, 17], ⟨289, true, (705059/1000000)⟩⟩, ⟨.polynomial 62, [97, 20, 82], ⟨13, true, (32911/100000)⟩⟩]
def state71 : List Endpoint := [⟨13, true, (32911/100000)⟩, ⟨289, true, (705059/1000000)⟩, ⟨249, true, (705059/1000000)⟩, ⟨35, true, (71051/100000)⟩, ⟨139, true, (41133/200000)⟩, ⟨678, true, (42593/250000)⟩, ⟨78, true, (25233/125000)⟩, ⟨367, true, (5533/50000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 63, [98, 95, 14], ⟨38, true, (155473/500000)⟩⟩, ⟨.polynomial 64, [98, 9, 76], ⟨56, true, (6861/20000)⟩⟩, ⟨.polynomial 92, [99, 8, 35], ⟨58, true, (105389/250000)⟩⟩, ⟨.polynomial 66, [97, 18, 38], ⟨239, true, (365229/1000000)⟩⟩, ⟨.polynomial 1, [95, 94, 16], ⟨245, true, (5371/12500)⟩⟩, ⟨.polynomial 67, [96, 93, 27], ⟨247, true, (21039/62500)⟩⟩, ⟨.polynomial 68, [95, 16, 83], ⟨125, true, (184643/500000)⟩⟩, ⟨.polynomial 69, [96, 16, 81], ⟨259, true, (66049/200000)⟩⟩]
def state72 : List Endpoint := [⟨259, true, (66049/200000)⟩, ⟨125, true, (184643/500000)⟩, ⟨247, true, (21039/62500)⟩, ⟨245, true, (5371/12500)⟩, ⟨239, true, (365229/1000000)⟩, ⟨58, true, (105389/250000)⟩, ⟨56, true, (6861/20000)⟩, ⟨38, true, (155473/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 70, [96, 95, 13], ⟨278, true, (89093/250000)⟩⟩, ⟨.polynomial 71, [32, 91, 83], ⟨359, true, (164461/500000)⟩⟩, ⟨.polynomial 72, [23, 92, 83], ⟨389, true, (197267/500000)⟩⟩, ⟨.polynomial 73, [22, 90, 88], ⟨145, true, (78663/250000)⟩⟩, ⟨.polynomial 77, [12, 10, 110, 56, 82], ⟨16, true, (35833/250000)⟩⟩, ⟨.polynomial 2, [16, 109, 13, 55, 81], ⟨15, true, (129781/1000000)⟩⟩, ⟨.polynomial 3, [115, 15, 113, 53, 76], ⟨29, true, (118721/1000000)⟩⟩, ⟨.polynomial 5, [107, 105, 106, 8, 79], ⟨126, true, (14257/125000)⟩⟩]
def state73 : List Endpoint := [⟨126, true, (14257/125000)⟩, ⟨29, true, (118721/1000000)⟩, ⟨15, true, (129781/1000000)⟩, ⟨16, true, (35833/250000)⟩, ⟨145, true, (78663/250000)⟩, ⟨389, true, (197267/500000)⟩, ⟨359, true, (164461/500000)⟩, ⟨278, true, (89093/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨126, true, (14257/125000)⟩, ⟨29, true, (118721/1000000)⟩, ⟨15, true, (129781/1000000)⟩, ⟨16, true, (35833/250000)⟩, ⟨145, true, (78663/250000)⟩, ⟨389, true, (197267/500000)⟩, ⟨359, true, (164461/500000)⟩, ⟨278, true, (89093/250000)⟩, ⟨259, true, (66049/200000)⟩, ⟨247, true, (21039/62500)⟩, ⟨245, true, (5371/12500)⟩, ⟨239, true, (365229/1000000)⟩, ⟨58, true, (105389/250000)⟩, ⟨56, true, (6861/20000)⟩, ⟨38, true, (155473/500000)⟩, ⟨13, true, (32911/100000)⟩, ⟨289, true, (705059/1000000)⟩, ⟨249, true, (705059/1000000)⟩, ⟨35, true, (71051/100000)⟩, ⟨139, true, (41133/200000)⟩, ⟨67, true, (3141/20000)⟩, ⟨127, true, (91643/500000)⟩, ⟨457, true, (32163/250000)⟩, ⟨456, true, (1523/6250)⟩, ⟨368, true, (62473/500000)⟩, ⟨689, true, (393051/1000000)⟩, ⟨478, true, (20081/200000)⟩, ⟨135, false, (86063/100000)⟩, ⟨189, true, (82011/250000)⟩, ⟨347, true, (40583/200000)⟩, ⟨369, true, (1327/10000)⟩, ⟨248, true, (109821/1000000)⟩, ⟨149, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (28657455653/55000000000)⟩, ⟨345, false, (17363788789/31250000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 26, 27, 28, 30, 32, 34, 40, 42, 50, 51, 56, 61, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 6, [70, 8, 17, 69, 43], ⟨269, true, (6977/50000)⟩⟩, ⟨.polynomial 8, [19, 63, 78, 64, 49], ⟨356, true, (40981/250000)⟩⟩, ⟨.polynomial 9, [33, 61, 19, 62, 45], ⟨489, true, (109831/1000000)⟩⟩, ⟨.polynomial 10, [68, 63, 67, 7, 42], ⟨148, true, (25209/200000)⟩⟩, ⟨.polynomial 81, [22, 59, 6, 10, 31], ⟨59, true, (63189/500000)⟩⟩, ⟨.polynomial 14, [19, 65, 17, 69, 43], ⟨48, true, (65371/500000)⟩⟩, ⟨.polynomial 15, [78, 3, 22, 70, 43], ⟨248, true, (109833/1000000)⟩⟩, ⟨.polynomial 16, [8, 39, 82, 24, 52], ⟨129, true, (30451/250000)⟩⟩]
def state74 : List Endpoint := [⟨129, true, (30451/250000)⟩, ⟨248, true, (109833/1000000)⟩, ⟨48, true, (65371/500000)⟩, ⟨59, true, (63189/500000)⟩, ⟨148, true, (25209/200000)⟩, ⟨489, true, (109831/1000000)⟩, ⟨356, true, (40981/250000)⟩, ⟨269, true, (6977/50000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 17, [19, 60, 24, 69, 45], ⟨279, true, (2254/15625)⟩⟩, ⟨.polynomial 84, [2, 39, 6, 82, 26, 33, 49], ⟨346, true, (12883/100000)⟩⟩, ⟨.polynomial 27, [38, 83, 26, 72, 2, 34, 51], ⟨369, true, (132731/1000000)⟩⟩, ⟨.polynomial 32, [29, 69, 13, 40, 26, 33, 38], ⟨47, true, (78287/500000)⟩⟩, ⟨.polynomial 96, [84, 69, 17, 21, 23, 38, 52], ⟨347, true, (203293/1000000)⟩⟩, ⟨.polynomial 87, [6, 46, 10, 34, 29, 71, 55], ⟨178, true, (113097/1000000)⟩⟩, ⟨.polynomial 97, [29, 39, 33, 88, 89, 38, 61], ⟨168, true, (9657/50000)⟩⟩, ⟨.polynomial 88, [33, 48, 17, 76, 30, 68, 42], ⟨79, true, (30057/200000)⟩⟩]
def state75 : List Endpoint := [⟨79, true, (30057/200000)⟩, ⟨168, true, (9657/50000)⟩, ⟨178, true, (113097/1000000)⟩, ⟨347, true, (203293/1000000)⟩, ⟨47, true, (78287/500000)⟩, ⟨369, true, (132731/1000000)⟩, ⟨346, true, (12883/100000)⟩, ⟨279, true, (2254/15625)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 39, [65, 93, 29], ⟨356, false, (217831/500000)⟩⟩, ⟨.polynomial 40, [94, 20, 79], ⟨13, true, (82333/250000)⟩⟩, ⟨.polynomial 43, [91, 18, 80], ⟨123, true, (37507/125000)⟩⟩, ⟨.polynomial 44, [92, 18, 8], ⟨239, true, (365271/1000000)⟩⟩, ⟨.polynomial 47, [88, 11, 73], ⟨259, true, (20641/62500)⟩⟩, ⟨.polynomial 101, [21, 87, 6], ⟨128, true, (100049/250000)⟩⟩, ⟨.polynomial 49, [9, 83, 79], ⟨349, true, (389293/1000000)⟩⟩, ⟨.polynomial 52, [9, 56, 75], ⟨189, true, (328071/1000000)⟩⟩]
def state76 : List Endpoint := [⟨189, true, (328071/1000000)⟩, ⟨349, true, (389293/1000000)⟩, ⟨128, true, (100049/250000)⟩, ⟨259, true, (20641/62500)⟩, ⟨239, true, (365271/1000000)⟩, ⟨123, true, (37507/125000)⟩, ⟨13, true, (82333/250000)⟩, ⟨356, false, (217831/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 99, [37, 70], ⟨46, true, (111667/1000000)⟩⟩, ⟨.polynomial 102, [48, 8], ⟨345, true, (2186/15625)⟩⟩, ⟨.polynomial 100, [0], ⟨135, false, (13439/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [77, 93, 101, 106, 15, 36, 53], ⟨467, true, (18851/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [77, 26, 41, 105, 10, 30], ⟨16, true, (143449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [77, 91, 0, 106, 23, 93, 25], ⟨468, true, (103051/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [78, 92, 1, 107, 14, 91, 63], ⟨679, true, (3289/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [65, 85, 51, 107, 25, 91, 1], ⟨478, true, (20089/200000)⟩⟩]
def state77 : List Endpoint := [⟨478, true, (20089/200000)⟩, ⟨679, true, (3289/31250)⟩, ⟨468, true, (103051/1000000)⟩, ⟨16, true, (143449/1000000)⟩, ⟨467, true, (18851/125000)⟩, ⟨135, false, (13439/15625)⟩, ⟨345, true, (2186/15625)⟩, ⟨46, true, (111667/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨478, true, (20089/200000)⟩, ⟨679, true, (3289/31250)⟩, ⟨468, true, (103051/1000000)⟩, ⟨16, true, (143449/1000000)⟩, ⟨467, true, (18851/125000)⟩, ⟨135, false, (13439/15625)⟩, ⟨46, true, (111667/1000000)⟩, ⟨189, true, (328071/1000000)⟩, ⟨349, true, (389293/1000000)⟩, ⟨128, true, (100049/250000)⟩, ⟨259, true, (20641/62500)⟩, ⟨239, true, (365271/1000000)⟩, ⟨123, true, (37507/125000)⟩, ⟨168, true, (9657/50000)⟩, ⟨347, true, (203293/1000000)⟩, ⟨369, true, (132731/1000000)⟩, ⟨346, true, (12883/100000)⟩, ⟨279, true, (2254/15625)⟩, ⟨129, true, (30451/250000)⟩, ⟨248, true, (109833/1000000)⟩, ⟨59, true, (63189/500000)⟩, ⟨356, true, (40981/250000)⟩, ⟨126, true, (14257/125000)⟩, ⟨15, true, (129781/1000000)⟩, ⟨389, true, (197267/500000)⟩, ⟨278, true, (89093/250000)⟩, ⟨247, true, (21039/62500)⟩, ⟨245, true, (5371/12500)⟩, ⟨56, true, (6861/20000)⟩, ⟨289, true, (705059/1000000)⟩, ⟨249, true, (705059/1000000)⟩, ⟨456, true, (1523/6250)⟩, ⟨149, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 17, 19, 21, 22, 23, 24, 25, 27, 30, 32, 34, 37, 39, 41, 42, 45, 48, 49, 55, 64, 65, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [41, 59, 22, 69, 30, 8, 32], ⟨469, true, (378521/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [42, 60, 23, 70, 30, 25, 8], ⟨689, true, (393177/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [42, 33, 67, 68, 32, 12], ⟨269, true, (69771/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [42, 2, 0, 69, 71, 64, 27], ⟨368, true, (31251/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [43, 58, 21, 30, 72, 65, 28], ⟨378, true, (104421/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [42, 3, 2, 67, 32, 62, 61], ⟨456, true, (9763/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [43, 55, 23, 31, 33, 63, 62], ⟨457, true, (64367/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [43, 56, 65, 2, 19, 16, 25], ⟨127, true, (183351/1000000)⟩⟩]
def state78 : List Endpoint := [⟨127, true, (183351/1000000)⟩, ⟨457, true, (64367/500000)⟩, ⟨456, true, (9763/40000)⟩, ⟨378, true, (104421/500000)⟩, ⟨368, true, (31251/250000)⟩, ⟨269, true, (69771/500000)⟩, ⟨689, true, (393177/1000000)⟩, ⟨469, true, (378521/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [44, 57, 66, 3, 19, 37], ⟨279, true, (144261/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [44, 62, 64, 2, 15, 37, 12], ⟨67, true, (15727/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [45, 63, 65, 3, 26, 31, 69], ⟨367, true, (110679/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [45, 44, 65, 66, 13, 24, 9], ⟨678, true, (42621/250000)⟩⟩, ⟨.polynomial 58, [1, 63], ⟨35, true, (710529/1000000)⟩⟩, ⟨.polynomial 59, [76, 14], ⟨249, true, (352549/500000)⟩⟩, ⟨.polynomial 60, [77, 15], ⟨289, true, (352549/500000)⟩⟩, ⟨.polynomial 62, [88, 18, 74], ⟨13, true, (329449/1000000)⟩⟩]
def state79 : List Endpoint := [⟨13, true, (329449/1000000)⟩, ⟨289, true, (352549/500000)⟩, ⟨249, true, (352549/500000)⟩, ⟨35, true, (710529/1000000)⟩, ⟨678, true, (42621/250000)⟩, ⟨367, true, (110679/1000000)⟩, ⟨67, true, (15727/100000)⟩, ⟨279, true, (144261/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 64, [88, 6, 67], ⟨56, true, (34327/100000)⟩⟩, ⟨.polynomial 66, [86, 14, 32], ⟨239, true, (365273/1000000)⟩⟩, ⟨.polynomial 1, [84, 83, 12], ⟨245, true, (17203/40000)⟩⟩, ⟨.polynomial 67, [85, 82, 23], ⟨247, true, (42101/125000)⟩⟩, ⟨.polynomial 68, [84, 12, 73], ⟨125, true, (369351/1000000)⟩⟩, ⟨.polynomial 69, [85, 12, 71], ⟨259, true, (330261/1000000)⟩⟩, ⟨.polynomial 70, [85, 84, 10], ⟨278, true, (89121/250000)⟩⟩, ⟨.polynomial 72, [18, 81, 72], ⟨389, true, (197421/500000)⟩⟩]
def state80 : List Endpoint := [⟨389, true, (197421/500000)⟩, ⟨278, true, (89121/250000)⟩, ⟨259, true, (330261/1000000)⟩, ⟨125, true, (369351/1000000)⟩, ⟨247, true, (42101/125000)⟩, ⟨245, true, (17203/40000)⟩, ⟨239, true, (365273/1000000)⟩, ⟨56, true, (34327/100000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨389, true, (197421/500000)⟩, ⟨278, true, (89121/250000)⟩, ⟨259, true, (330261/1000000)⟩, ⟨125, true, (369351/1000000)⟩, ⟨247, true, (42101/125000)⟩, ⟨245, true, (17203/40000)⟩, ⟨239, true, (365273/1000000)⟩, ⟨56, true, (34327/100000)⟩, ⟨13, true, (329449/1000000)⟩, ⟨289, true, (352549/500000)⟩, ⟨249, true, (352549/500000)⟩, ⟨35, true, (710529/1000000)⟩, ⟨127, true, (183351/1000000)⟩, ⟨457, true, (64367/500000)⟩, ⟨456, true, (9763/40000)⟩, ⟨368, true, (31251/250000)⟩, ⟨478, true, (20089/200000)⟩, ⟨135, false, (13439/15625)⟩, ⟨189, true, (328071/1000000)⟩, ⟨347, true, (203293/1000000)⟩, ⟨369, true, (132731/1000000)⟩, ⟨129, true, (30451/250000)⟩, ⟨248, true, (109833/1000000)⟩, ⟨59, true, (63189/500000)⟩, ⟨15, true, (129781/1000000)⟩, ⟨149, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 20, 24, 29, 31, 38, 39, 42, 43, 44, 47, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 77, [8, 7, 65, 24, 38], ⟨16, true, (143579/1000000)⟩⟩, ⟨.polynomial 2, [12, 64, 9, 24, 37], ⟨15, true, (6497/50000)⟩⟩, ⟨.polynomial 3, [70, 11, 68, 23, 32], ⟨29, true, (11873/100000)⟩⟩, ⟨.polynomial 5, [62, 60, 61, 6, 35], ⟨126, true, (22813/200000)⟩⟩, ⟨.polynomial 6, [62, 6, 14, 61, 36], ⟨269, true, (34887/250000)⟩⟩, ⟨.polynomial 8, [16, 56, 70, 57, 42], ⟨356, true, (163927/1000000)⟩⟩, ⟨.polynomial 9, [28, 54, 16, 55, 38], ⟨489, true, (54919/500000)⟩⟩, ⟨.polynomial 15, [67, 0, 16, 60, 35], ⟨248, true, (109839/1000000)⟩⟩]
def state81 : List Endpoint := [⟨248, true, (109839/1000000)⟩, ⟨489, true, (54919/500000)⟩, ⟨356, true, (163927/1000000)⟩, ⟨269, true, (34887/250000)⟩, ⟨126, true, (22813/200000)⟩, ⟨29, true, (11873/100000)⟩, ⟨15, true, (6497/50000)⟩, ⟨16, true, (143579/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 16, [5, 33, 71, 18, 42], ⟨129, true, (30453/250000)⟩⟩, ⟨.polynomial 17, [15, 50, 18, 59, 37], ⟨279, true, (144267/1000000)⟩⟩, ⟨.polynomial 84, [2, 30, 3, 71, 20, 25, 39], ⟨346, true, (16111/125000)⟩⟩, ⟨.polynomial 27, [29, 72, 20, 62, 2, 26, 41], ⟨369, true, (33187/250000)⟩⟩, ⟨.polynomial 32, [23, 59, 10, 31, 20, 25, 29], ⟨47, true, (3137/20000)⟩⟩, ⟨.polynomial 96, [73, 59, 13, 17, 19, 29, 42], ⟨347, true, (50879/250000)⟩⟩, ⟨.polynomial 87, [6, 40, 7, 26, 23, 61, 45], ⟨178, true, (113111/1000000)⟩⟩, ⟨.polynomial 88, [26, 41, 13, 65, 23, 57, 32], ⟨79, true, (30087/200000)⟩⟩]
def state82 : List Endpoint := [⟨79, true, (30087/200000)⟩, ⟨178, true, (113111/1000000)⟩, ⟨347, true, (50879/250000)⟩, ⟨47, true, (3137/20000)⟩, ⟨369, true, (33187/250000)⟩, ⟨346, true, (16111/125000)⟩, ⟨279, true, (144267/1000000)⟩, ⟨129, true, (30453/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 40, [81, 15, 67], ⟨13, true, (329579/1000000)⟩⟩, ⟨.polynomial 42, [78, 74, 11], ⟨235, true, (349927/1000000)⟩⟩, ⟨.polynomial 44, [79, 13, 6], ⟨239, true, (22831/62500)⟩⟩, ⟨.polynomial 47, [75, 9, 61], ⟨259, true, (330267/1000000)⟩⟩, ⟨.polynomial 49, [6, 70, 66], ⟨349, true, (97379/250000)⟩⟩, ⟨.polynomial 52, [6, 47, 62], ⟨189, true, (65617/200000)⟩⟩, ⟨.polynomial 99, [29, 57], ⟨46, true, (55869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [62, 77, 85, 90, 10, 27, 39], ⟨467, true, (150913/1000000)⟩⟩]
def state83 : List Endpoint := [⟨467, true, (150913/1000000)⟩, ⟨46, true, (55869/500000)⟩, ⟨189, true, (65617/200000)⟩, ⟨349, true, (97379/250000)⟩, ⟨259, true, (330267/1000000)⟩, ⟨239, true, (22831/62500)⟩, ⟨235, true, (349927/1000000)⟩, ⟨13, true, (329579/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨467, true, (150913/1000000)⟩, ⟨46, true, (55869/500000)⟩, ⟨189, true, (65617/200000)⟩, ⟨349, true, (97379/250000)⟩, ⟨259, true, (330267/1000000)⟩, ⟨239, true, (22831/62500)⟩, ⟨235, true, (349927/1000000)⟩, ⟨13, true, (329579/1000000)⟩, ⟨79, true, (30087/200000)⟩, ⟨369, true, (33187/250000)⟩, ⟨346, true, (16111/125000)⟩, ⟨279, true, (144267/1000000)⟩, ⟨129, true, (30453/250000)⟩, ⟨356, true, (163927/1000000)⟩, ⟨126, true, (22813/200000)⟩, ⟨15, true, (6497/50000)⟩, ⟨389, true, (197421/500000)⟩, ⟨278, true, (89121/250000)⟩, ⟨247, true, (42101/125000)⟩, ⟨245, true, (17203/40000)⟩, ⟨56, true, (34327/100000)⟩, ⟨289, true, (352549/500000)⟩, ⟨249, true, (352549/500000)⟩, ⟨456, true, (9763/40000)⟩, ⟨149, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (438109/500000)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 18, 20, 22, 24, 25, 28, 29, 31, 33, 34, 38, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 92, 93] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [35, 13, 20, 58, 7, 15], ⟨16, true, (143647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [35, 48, 0, 59, 9, 47, 26], ⟨679, true, (105269/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [34, 49, 16, 56, 24, 5, 26], ⟨469, true, (189283/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [34, 26, 54, 55, 25, 7], ⟨269, true, (139549/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [34, 1, 0, 56, 57, 52, 20], ⟨368, true, (31259/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [35, 47, 16, 23, 58, 53, 21], ⟨378, true, (3266/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [34, 43, 17, 23, 25, 51, 50], ⟨457, true, (16097/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [34, 44, 53, 1, 12, 28], ⟨279, true, (14427/100000)⟩⟩]
def state84 : List Endpoint := [⟨279, true, (14427/100000)⟩, ⟨457, true, (16097/125000)⟩, ⟨378, true, (3266/15625)⟩, ⟨368, true, (31259/250000)⟩, ⟨269, true, (139549/1000000)⟩, ⟨469, true, (189283/500000)⟩, ⟨679, true, (105269/1000000)⟩, ⟨16, true, (143647/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [34, 49, 51, 1, 9, 28, 7], ⟨67, true, (78699/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [35, 50, 52, 2, 19, 22, 56], ⟨367, true, (110689/1000000)⟩⟩, ⟨.polynomial 58, [0, 49], ⟨35, true, (710539/1000000)⟩⟩, ⟨.polynomial 59, [60, 9], ⟨249, true, (705119/1000000)⟩⟩, ⟨.polynomial 60, [61, 10], ⟨289, true, (705119/1000000)⟩⟩, ⟨.polynomial 62, [71, 12, 60], ⟨13, true, (329647/1000000)⟩⟩, ⟨.polynomial 63, [72, 69, 9], ⟨38, true, (77759/250000)⟩⟩, ⟨.polynomial 64, [72, 6, 54], ⟨56, true, (171699/500000)⟩⟩]
def state85 : List Endpoint := [⟨56, true, (171699/500000)⟩, ⟨38, true, (77759/250000)⟩, ⟨13, true, (329647/1000000)⟩, ⟨289, true, (705119/1000000)⟩, ⟨249, true, (705119/1000000)⟩, ⟨35, true, (710539/1000000)⟩, ⟨367, true, (110689/1000000)⟩, ⟨67, true, (78699/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 66, [70, 12, 25], ⟨239, true, (365297/1000000)⟩⟩, ⟨.polynomial 67, [69, 66, 17], ⟨247, true, (336913/1000000)⟩⟩, ⟨.polynomial 69, [68, 10, 56], ⟨259, true, (33027/100000)⟩⟩, ⟨.polynomial 72, [13, 65, 56], ⟨389, true, (24689/62500)⟩⟩, ⟨.polynomial 73, [13, 63, 61], ⟨145, true, (39347/125000)⟩⟩, ⟨.polynomial 103, [60, 59, 19], ⟨569, true, (291269/1000000)⟩⟩, ⟨.polynomial 77, [8, 6, 80, 37, 57], ⟨16, true, (71861/500000)⟩⟩, ⟨.polynomial 3, [83, 10, 82, 35, 52], ⟨29, true, (23747/200000)⟩⟩]
def state86 : List Endpoint := [⟨29, true, (23747/200000)⟩, ⟨16, true, (71861/500000)⟩, ⟨569, true, (291269/1000000)⟩, ⟨145, true, (39347/125000)⟩, ⟨389, true, (24689/62500)⟩, ⟨259, true, (33027/100000)⟩, ⟨247, true, (336913/1000000)⟩, ⟨239, true, (365297/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨29, true, (23747/200000)⟩, ⟨16, true, (71861/500000)⟩, ⟨569, true, (291269/1000000)⟩, ⟨145, true, (39347/125000)⟩, ⟨389, true, (24689/62500)⟩, ⟨259, true, (33027/100000)⟩, ⟨247, true, (336913/1000000)⟩, ⟨239, true, (365297/1000000)⟩, ⟨38, true, (77759/250000)⟩, ⟨289, true, (705119/1000000)⟩, ⟨249, true, (705119/1000000)⟩, ⟨35, true, (710539/1000000)⟩, ⟨368, true, (31259/250000)⟩, ⟨189, true, (65617/200000)⟩, ⟨235, true, (349927/1000000)⟩, ⟨149, true, (153987/500000)⟩, ⟨389, false, (69/100)⟩, ⟨128, false, (230591823687/275000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 19, 26, 30, 48, 51, 53, 54, 55, 57, 60, 61, 62, 64, 66, 67, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 6, [32, 5, 10, 31, 19], ⟨269, true, (4361/31250)⟩⟩, ⟨.polynomial 80, [12, 31, 38, 15, 22], ⟨357, true, (35733/250000)⟩⟩, ⟨.polynomial 16, [2, 17, 38, 12, 22], ⟨129, true, (15227/125000)⟩⟩, ⟨.polynomial 17, [10, 25, 12, 30, 19], ⟨279, true, (144273/1000000)⟩⟩, ⟨.polynomial 27, [17, 38, 13, 32, 1, 16, 21], ⟨369, true, (132757/1000000)⟩⟩, ⟨.polynomial 40, [43, 6, 33], ⟨13, true, (164861/500000)⟩⟩, ⟨.polynomial 44, [40, 5, 1], ⟨239, true, (365309/1000000)⟩⟩, ⟨.polynomial 47, [37, 3, 30], ⟨259, true, (330273/1000000)⟩⟩]
def state87 : List Endpoint := [⟨259, true, (330273/1000000)⟩, ⟨239, true, (365309/1000000)⟩, ⟨13, true, (164861/500000)⟩, ⟨369, true, (132757/1000000)⟩, ⟨279, true, (144273/1000000)⟩, ⟨129, true, (15227/125000)⟩, ⟨357, true, (35733/250000)⟩, ⟨269, true, (4361/31250)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 104, [11], ⟨134, false, (85653/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [27, 34, 5, 15, 42, 38, 13], ⟨378, true, (20913/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [26, 32, 37, 0, 3, 19], ⟨279, true, (5771/40000)⟩⟩]
def state88 : List Endpoint := [⟨279, true, (5771/40000)⟩, ⟨378, true, (20913/100000)⟩, ⟨134, false, (85653/125000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-77759/250000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-710539/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-164861/500000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-365309/1000000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-705119/1000000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-705119/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-330273/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((85653/125000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-4361/31250),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-35733/250000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-5771/40000),[])]
def factor14 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-291269/1000000),[])]
def factor30 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor31 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state88, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (77759/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((77759/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (710539/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((710539/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (164861/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((164861/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (365309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((365309/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (705119/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((705119/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (705119/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((705119/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (330273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((330273/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (85653/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((85653/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (4361/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((4361/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (35733/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((35733/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (5771/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((5771/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (291269/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((291269/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((128091/1000000),(97341/200000)), ((62537/500000),(489147/1000000)), ((572603/1000000),(424691/500000)), ((212589/500000),(395319/500000)), ((446863/1000000),(424691/500000)), ((547481/1000000),(871649/1000000)), ((264359/1000000),(309679/500000)), ((128091/1000000),(28047/62500)), ((134541/500000),(177767/250000)), ((552383/1000000),(873327/1000000)), ((414963/500000),1), ((34637/200000),(286521/500000)), ((62537/500000),(260199/500000)), ((100709/125000),1)]

def box0 : Box := [((6217/50000),(248707/500000)), ((61891/500000),(506403/1000000)), ((274339/500000),(27241/31250)), ((84909/200000),(27241/31250)), ((55169/125000),(27241/31250)), ((266367/500000),(43783/50000)), ((262459/1000000),(320869/500000)), ((6217/50000),(91177/200000)), ((253781/1000000),(364597/500000)), ((546803/1000000),(220/251)), ((828901/1000000),1), ((76577/500000),(31657/55000)), ((61891/500000),(1317/2500)), ((80473/100000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(76577/500000)⟩, ⟨1,2,true,(274339/500000)⟩, ⟨2,0,false,(248707/500000)⟩, ⟨3,1,false,(506403/1000000)⟩, ⟨4,10,true,(828901/1000000)⟩, ⟨4,13,true,(80473/100000)⟩, ⟨5,12,false,(1317/2500)⟩, ⟨6,4,true,(55169/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpppmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((6217/50000),(248707/500000)), ((61891/500000),(506403/1000000)), ((274339/500000),(34823/40000)), ((84909/200000),(810657/1000000)), ((55169/125000),(27241/31250)), ((266367/500000),(43783/50000)), ((131667/500000),(640561/1000000)), ((31133/250000),(91177/200000)), ((268057/1000000),(2277/3125)), ((546903/1000000),(220/251)), ((828901/1000000),1), ((76577/500000),(31657/55000)), ((61891/500000),(1317/2500)), ((80473/100000),1)]
def cutGroup1 : List Cut := [⟨7,2,false,(34823/40000)⟩, ⟨8,3,false,(810657/1000000)⟩, ⟨9,7,true,(31133/250000)⟩, ⟨10,6,false,(640561/1000000)⟩, ⟨11,6,true,(131667/500000)⟩, ⟨12,8,false,(2277/3125)⟩, ⟨13,8,true,(268057/1000000)⟩, ⟨14,9,true,(546903/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31133/250000),(248707/500000)), ((62091/500000),(506403/1000000)), ((274339/500000),(214639/250000)), ((84909/200000),(810657/1000000)), ((55169/125000),(214639/250000)), ((266367/500000),(873431/1000000)), ((131667/500000),(640561/1000000)), ((31133/250000),(227243/500000)), ((268057/1000000),(2277/3125)), ((546903/1000000),(220/251)), ((828901/1000000),1), ((76577/500000),(31657/55000)), ((62091/500000),(1317/2500)), ((80473/100000),1)]
def cutGroup2 : List Cut := [⟨15,7,false,(227243/500000)⟩, ⟨16,4,false,(34823/40000)⟩, ⟨17,0,true,(31133/250000)⟩, ⟨18,2,false,(214639/250000)⟩, ⟨19,4,false,(214639/250000)⟩, ⟨20,5,false,(873431/1000000)⟩, ⟨21,12,true,(62091/500000)⟩, ⟨22,1,true,(62091/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((63319/500000),(489389/1000000)), ((31133/250000),(506403/1000000)), ((112809/200000),(214639/250000)), ((84949/200000),(810657/1000000)), ((55169/125000),(214639/250000)), ((540983/1000000),(873431/1000000)), ((131667/500000),(640561/1000000)), ((31133/250000),(227243/500000)), ((268057/1000000),(2277/3125)), ((546903/1000000),(220/251)), ((828901/1000000),1), ((4929/31250),(31657/55000)), ((31133/250000),(1317/2500)), ((80473/100000),1)]
def cutGroup3 : List Cut := [⟨23,3,true,(84949/200000)⟩, ⟨24,5,true,(540983/1000000)⟩, ⟨25,0,true,(63319/500000)⟩, ⟨26,1,true,(31133/250000)⟩, ⟨0,11,true,(4929/31250)⟩, ⟨1,2,true,(112809/200000)⟩, ⟨2,0,false,(489389/1000000)⟩, ⟨27,12,true,(31133/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((63319/500000),(489389/1000000)), ((31133/250000),(493247/1000000)), ((112809/200000),(171513/200000)), ((84949/200000),(79671/100000)), ((445517/1000000),(214639/250000)), ((540983/1000000),(436651/500000)), ((131667/500000),(640561/1000000)), ((31133/250000),(227243/500000)), ((268057/1000000),(2277/3125)), ((546903/1000000),(220/251)), ((829651/1000000),1), ((4929/31250),(31657/55000)), ((31133/250000),(262797/500000)), ((805419/1000000),1)]
def cutGroup4 : List Cut := [⟨3,1,false,(493247/1000000)⟩, ⟨4,10,true,(829651/1000000)⟩, ⟨4,13,true,(805419/1000000)⟩, ⟨5,12,false,(262797/500000)⟩, ⟨6,4,true,(445517/1000000)⟩, ⟨7,2,false,(171513/200000)⟩, ⟨8,3,false,(79671/100000)⟩, ⟨28,5,false,(436651/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((63319/500000),(489389/1000000)), ((31133/250000),(493247/1000000)), ((112809/200000),(171513/200000)), ((84949/200000),(79671/100000)), ((445517/1000000),(214639/250000)), ((540983/1000000),(436651/500000)), ((66021/250000),(626489/1000000)), ((12687/100000),(112597/250000)), ((268807/1000000),(357751/500000)), ((275407/500000),(220/251)), ((829651/1000000),1), ((4929/31250),(31657/55000)), ((31133/250000),(104993/200000)), ((805419/1000000),1)]
def cutGroup5 : List Cut := [⟨9,7,true,(12687/100000)⟩, ⟨29,12,false,(104993/200000)⟩, ⟨10,6,false,(626489/1000000)⟩, ⟨11,6,true,(66021/250000)⟩, ⟨12,8,false,(357751/500000)⟩, ⟨13,8,true,(268807/1000000)⟩, ⟨14,9,true,(275407/500000)⟩, ⟨15,7,false,(112597/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((12687/100000),(489389/1000000)), ((124711/1000000),(493247/1000000)), ((112809/200000),(106807/125000)), ((84983/200000),(79671/100000)), ((445517/1000000),(106807/125000)), ((540983/1000000),(87259/100000)), ((66021/250000),(626489/1000000)), ((12687/100000),(112597/250000)), ((268807/1000000),(357751/500000)), ((275407/500000),(220/251)), ((829651/1000000),1), ((4929/31250),(31657/55000)), ((124711/1000000),(104993/200000)), ((805419/1000000),1)]
def cutGroup6 : List Cut := [⟨16,4,false,(171513/200000)⟩, ⟨30,3,true,(84983/200000)⟩, ⟨17,0,true,(12687/100000)⟩, ⟨18,2,false,(106807/125000)⟩, ⟨19,4,false,(106807/125000)⟩, ⟨20,5,false,(87259/100000)⟩, ⟨21,12,true,(124711/1000000)⟩, ⟨22,1,true,(124711/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((127441/1000000),(97341/200000)), ((124807/1000000),(493247/1000000)), ((572603/1000000),(106807/125000)), ((212501/500000),(79671/100000)), ((445517/1000000),(106807/125000)), ((543997/1000000),(87259/100000)), ((66021/250000),(626489/1000000)), ((12687/100000),(112597/250000)), ((268807/1000000),(357751/500000)), ((275407/500000),(220/251)), ((829651/1000000),1), ((34637/200000),(31657/55000)), ((124807/1000000),(104993/200000)), ((805419/1000000),1)]
def cutGroup7 : List Cut := [⟨23,3,true,(212501/500000)⟩, ⟨24,5,true,(543997/1000000)⟩, ⟨25,0,true,(127441/1000000)⟩, ⟨26,1,true,(124807/1000000)⟩, ⟨0,11,true,(34637/200000)⟩, ⟨1,2,true,(572603/1000000)⟩, ⟨2,0,false,(97341/200000)⟩, ⟨27,12,true,(124807/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((127441/1000000),(97341/200000)), ((124807/1000000),(489147/1000000)), ((572603/1000000),(850849/1000000)), ((212501/500000),(395319/500000)), ((446863/1000000),(106807/125000)), ((543997/1000000),(436271/500000)), ((66021/250000),(626489/1000000)), ((12687/100000),(112597/250000)), ((268807/1000000),(357751/500000)), ((275407/500000),(220/251)), ((414963/500000),1), ((34637/200000),(31657/55000)), ((124807/1000000),(524183/1000000)), ((100709/125000),1)]
def cutGroup8 : List Cut := [⟨3,1,false,(489147/1000000)⟩, ⟨4,10,true,(414963/500000)⟩, ⟨4,13,true,(100709/125000)⟩, ⟨6,4,true,(446863/1000000)⟩, ⟨6,12,false,(524183/1000000)⟩, ⟨7,2,false,(850849/1000000)⟩, ⟨8,3,false,(395319/500000)⟩, ⟨28,5,false,(436271/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((127441/1000000),(97341/200000)), ((124807/1000000),(489147/1000000)), ((572603/1000000),(850849/1000000)), ((212501/500000),(395319/500000)), ((446863/1000000),(106807/125000)), ((543997/1000000),(436271/500000)), ((264359/1000000),(309679/500000)), ((128091/1000000),(112597/250000)), ((134541/500000),(177767/250000)), ((552383/1000000),(873327/1000000)), ((414963/500000),1), ((34637/200000),(31657/55000)), ((124807/1000000),(260199/500000)), ((100709/125000),1)]
def cutGroup9 : List Cut := [⟨9,7,true,(128091/1000000)⟩, ⟨29,12,false,(260199/500000)⟩, ⟨10,6,false,(309679/500000)⟩, ⟨11,6,true,(264359/1000000)⟩, ⟨31,9,false,(873327/1000000)⟩, ⟨12,8,false,(177767/250000)⟩, ⟨13,8,true,(134541/500000)⟩, ⟨14,9,true,(552383/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((128091/1000000),(97341/200000)), ((124807/1000000),(489147/1000000)), ((572603/1000000),(424691/500000)), ((425049/1000000),(395319/500000)), ((446863/1000000),(424691/500000)), ((543997/1000000),(871649/1000000)), ((264359/1000000),(309679/500000)), ((128091/1000000),(28047/62500)), ((134541/500000),(177767/250000)), ((552383/1000000),(873327/1000000)), ((414963/500000),1), ((34637/200000),(286521/500000)), ((124807/1000000),(260199/500000)), ((100709/125000),1)]
def cutGroup10 : List Cut := [⟨15,7,false,(28047/62500)⟩, ⟨16,4,false,(850849/1000000)⟩, ⟨30,3,true,(425049/1000000)⟩, ⟨17,0,true,(128091/1000000)⟩, ⟨18,2,false,(424691/500000)⟩, ⟨18,11,false,(286521/500000)⟩, ⟨19,4,false,(424691/500000)⟩, ⟨20,5,false,(871649/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨21,12,true,(62537/500000)⟩, ⟨22,1,true,(62537/500000)⟩, ⟨23,3,true,(212589/500000)⟩, ⟨24,5,true,(547481/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmmpppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state88, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmmpppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS hQRS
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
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
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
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
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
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
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  exact coordinate_bounds p hbox hs hstate88


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-42142743661/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-12253292501/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((860449761/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-9992562243/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-19594262529/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6693636071/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-11489829263/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-15525811453/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-68541259199/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((15263107117/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (6,8,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨139, false, (83658688837/125000000000)⟩, ⟨359, false, (181077/250000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨125, false, (160629095503/200000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨124, false, (430758315093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨235, false, (181077/250000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨38, false, (280019046867/500000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨34, false, (372430109703/500000000000)⟩, ⟨28, false, (528936484539/1000000000000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨24, false, (635372915151/1000000000000)⟩, ⟨23, false, (17626216257/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (8199134747/62500000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (126611146381/1000000000000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨345, true, (75309/500000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (301247363509/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (86421644613/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (298203907461/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (258082618297/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((258082618297/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (278200483373/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((278200483373/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (341924956609/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((341924956609/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (83658688837/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((83658688837/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (181077/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((181077/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (12486282527/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((12486282527/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (424691/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((424691/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (390615216751/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((390615216751/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (13170295553/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((13170295553/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (437463/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((437463/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (417150514041/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((417150514041/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (160629095503/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((160629095503/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (437463/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((437463/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (430758315093/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((430758315093/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (157835585973/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((157835585973/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (181077/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((181077/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (417375570281/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((417375570281/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (100905263807/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((100905263807/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (280019046867/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((280019046867/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (157891195289/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((157891195289/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (424691/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((424691/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (372430109703/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((372430109703/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (528936484539/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((528936484539/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (26579007027/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((26579007027/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (635372915151/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((635372915151/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (17626216257/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((17626216257/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (8199134747/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-8199134747/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23150092737/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23150092737/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (126611146381/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-126611146381/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (221799516627/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-221799516627/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (75309/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-75309/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (301247363509/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-301247363509/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (487656854459/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-487656854459/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (86421644613/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-86421644613/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (298203907461/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-298203907461/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 1 6 7 8 9
def clause : Clause := [[(1,[678, 149]), (-1,[789, 146]), (-1,[689, 147]), (-1,[679, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := earSupportTerms (8,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(1,[35, 16]), (-1,[13, 56]), (-1,[36, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨0,3,1,8,9⟩
def clause : Clause := [[(-1,[13, 89]), (-1,[38, 19]), (1,[39, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 1 7 2 4 8 9
def clause : Clause := [[(-1,[248, 179]), (-1,[489, 127]), (-1,[289, 147]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def terms : SignedPoly := earSupportTerms (9,1,0,3,8) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C88

namespace C89
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 6 8 0 3 1 9
def clause : Clause := [[(-1,[13, 689]), (-1,[139, 68]), (-1,[19, 368]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.supportPent (0,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [[(-1,[23, 57]), (-1,[25, 37]), (1,[27, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C102

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 8 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 9 1 0 3 8 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    signed_clause hs C102.terms (by
      have h := p.upper_area.1
      norm_num [C102.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [71, 66, 48], ⟨245, true, (158593/500000)⟩⟩, ⟨.polynomial 1, [58, 52, 41], ⟨349, true, (312611/1000000)⟩⟩, ⟨.polynomial 2, [89, 80, 88, 81, 21], ⟨15, true, (3503/31250)⟩⟩, ⟨.polynomial 3, [94, 63, 92, 66, 13], ⟨29, true, (5423/50000)⟩⟩, ⟨.polynomial 4, [78, 72, 77, 73, 13], ⟨234, true, (1616/15625)⟩⟩, ⟨.polynomial 5, [77, 71, 76, 72, 19], ⟨126, true, (10633/100000)⟩⟩, ⟨.polynomial 6, [77, 70, 74, 72, 20], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [94, 63, 91, 66, 30], ⟨358, true, (71533/500000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (71533/500000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (10633/100000)⟩, ⟨234, true, (1616/15625)⟩, ⟨29, true, (5423/50000)⟩, ⟨15, true, (3503/31250)⟩, ⟨349, true, (312611/1000000)⟩, ⟨245, true, (158593/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [96, 62, 93, 66, 29], ⟨346, true, (6827/62500)⟩⟩, ⟨.polynomial 9, [96, 63, 94, 64, 30], ⟨356, true, (42593/250000)⟩⟩, ⟨.polynomial 10, [5, 49, 78, 66, 17], ⟨248, true, (94927/1000000)⟩⟩, ⟨.polynomial 11, [0, 56, 79, 57, 25], ⟨489, true, (106333/1000000)⟩⟩, ⟨.polynomial 12, [70, 58, 68, 61, 20], ⟨148, true, (127563/1000000)⟩⟩, ⟨.polynomial 13, [71, 53, 11, 57, 13], ⟨347, true, (109/800)⟩⟩, ⟨.polynomial 14, [101, 79, 95, 90, 39], ⟨357, true, (136181/1000000)⟩⟩, ⟨.polynomial 15, [101, 58, 93, 73, 18], ⟨14, true, (44487/250000)⟩⟩]
def state1 : List Endpoint := [⟨14, true, (44487/250000)⟩, ⟨357, true, (136181/1000000)⟩, ⟨347, true, (109/800)⟩, ⟨148, true, (127563/1000000)⟩, ⟨489, true, (106333/1000000)⟩, ⟨248, true, (94927/1000000)⟩, ⟨356, true, (42593/250000)⟩, ⟨346, true, (6827/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [100, 62, 96, 72, 21], ⟨48, true, (116319/1000000)⟩⟩, ⟨.polynomial 17, [91, 5, 77, 73, 19], ⟨248, true, (108841/1000000)⟩⟩, ⟨.polynomial 18, [14, 61, 96, 86, 35], ⟨129, true, (113569/1000000)⟩⟩, ⟨.polynomial 19, [92, 47, 79, 70, 21], ⟨279, true, (66161/500000)⟩⟩, ⟨.polynomial 20, [92, 101, 64, 112, 90, 17, 38], ⟨127, true, (148657/1000000)⟩⟩, ⟨.polynomial 21, [79, 103, 75, 104, 12, 18, 43], ⟨146, true, (95337/500000)⟩⟩, ⟨.polynomial 22, [80, 103, 66, 109, 8, 19, 40], ⟨137, true, (175463/1000000)⟩⟩, ⟨.polynomial 23, [109, 89, 77, 115, 108, 90, 39], ⟨16, true, (55163/500000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (55163/500000)⟩, ⟨137, true, (175463/1000000)⟩, ⟨146, true, (95337/500000)⟩, ⟨127, true, (148657/1000000)⟩, ⟨279, true, (66161/500000)⟩, ⟨129, true, (113569/1000000)⟩, ⟨248, true, (108841/1000000)⟩, ⟨48, true, (116319/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [66, 20, 101, 92, 7, 17, 33], ⟨46, true, (25683/250000)⟩⟩, ⟨.polynomial 25, [69, 85, 66, 6, 12, 5, 37], ⟨178, true, (26283/250000)⟩⟩, ⟨.polynomial 26, [25, 80, 92, 84, 97, 81, 41], ⟨456, true, (18027/100000)⟩⟩, ⟨.polynomial 27, [98, 4, 89, 85, 97, 81, 42], ⟨467, true, (132289/1000000)⟩⟩, ⟨.polynomial 28, [59, 103, 88, 82, 9, 80, 38], ⟨369, true, (757/6250)⟩⟩, ⟨.polynomial 29, [121, 73, 94, 13, 110, 101, 30], ⟨27, true, (78943/500000)⟩⟩, ⟨.polynomial 30, [112, 74, 65, 14, 111, 8, 31], ⟨67, true, (108247/1000000)⟩⟩, ⟨.polynomial 31, [59, 89, 81, 75, 82, 18, 31], ⟨378, true, (153177/1000000)⟩⟩]
def state3 : List Endpoint := [⟨378, true, (153177/1000000)⟩, ⟨67, true, (108247/1000000)⟩, ⟨27, true, (78943/500000)⟩, ⟨369, true, (757/6250)⟩, ⟨467, true, (132289/1000000)⟩, ⟨456, true, (18027/100000)⟩, ⟨178, true, (26283/250000)⟩, ⟨46, true, (25683/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [60, 10, 61, 76, 62, 19, 32], ⟨678, true, (107607/1000000)⟩⟩, ⟨.polynomial 33, [120, 77, 30, 19, 119, 80, 39], ⟨47, true, (31129/250000)⟩⟩, ⟨.polynomial 34, [26, 10, 114, 88, 118, 72, 56], ⟨168, true, (37019/250000)⟩⟩, ⟨.polynomial 35, [107, 65, 78, 97, 16, 7, 47], ⟨167, true, (98663/1000000)⟩⟩, ⟨.polynomial 36, [126, 11, 107], ⟨24, true, (72183/250000)⟩⟩, ⟨.polynomial 37, [7, 118, 102], ⟨25, true, (171943/500000)⟩⟩, ⟨.polynomial 38, [123, 13, 29], ⟨34, true, (76241/250000)⟩⟩, ⟨.polynomial 39, [61, 124, 29], ⟨56, false, (58601/100000)⟩⟩]
def state4 : List Endpoint := [⟨56, false, (58601/100000)⟩, ⟨34, true, (76241/250000)⟩, ⟨25, true, (171943/500000)⟩, ⟨24, true, (72183/250000)⟩, ⟨167, true, (98663/1000000)⟩, ⟨168, true, (37019/250000)⟩, ⟨47, true, (31129/250000)⟩, ⟨678, true, (107607/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨56, false, (58601/100000)⟩, ⟨34, true, (76241/250000)⟩, ⟨25, true, (171943/500000)⟩, ⟨24, true, (72183/250000)⟩, ⟨167, true, (98663/1000000)⟩, ⟨168, true, (37019/250000)⟩, ⟨47, true, (31129/250000)⟩, ⟨678, true, (107607/1000000)⟩, ⟨378, true, (153177/1000000)⟩, ⟨67, true, (108247/1000000)⟩, ⟨27, true, (78943/500000)⟩, ⟨369, true, (757/6250)⟩, ⟨467, true, (132289/1000000)⟩, ⟨456, true, (18027/100000)⟩, ⟨178, true, (26283/250000)⟩, ⟨46, true, (25683/250000)⟩, ⟨16, true, (55163/500000)⟩, ⟨127, true, (148657/1000000)⟩, ⟨279, true, (66161/500000)⟩, ⟨129, true, (113569/1000000)⟩, ⟨248, true, (108841/1000000)⟩, ⟨48, true, (116319/1000000)⟩, ⟨357, true, (136181/1000000)⟩, ⟨148, true, (127563/1000000)⟩, ⟨356, true, (42593/250000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (10633/100000)⟩, ⟨15, true, (3503/31250)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨139, false, (83658688837/125000000000)⟩, ⟨359, false, (181077/250000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨125, false, (160629095503/200000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨124, false, (430758315093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨235, false, (181077/250000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨38, false, (280019046867/500000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨34, false, (372430109703/500000000000)⟩, ⟨28, false, (528936484539/1000000000000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨24, false, (635372915151/1000000000000)⟩, ⟨23, false, (17626216257/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨345, true, (75309/500000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 25, 27, 30, 33, 34, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 72, 73, 74, 75, 76, 77, 80, 83, 84, 85, 86, 87, 89, 91, 93, 94, 95, 96, 98, 99, 100, 101, 102, 105, 106, 108, 111, 112, 114, 115, 117, 118, 121, 124, 125, 127, 129, 130, 131, 133] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [50, 89, 22], ⟨37, false, (620201/1000000)⟩⟩, ⟨.polynomial 41, [92, 17, 73], ⟨13, true, (148163/500000)⟩⟩, ⟨.polynomial 42, [8, 91, 70], ⟨45, true, (77629/250000)⟩⟩, ⟨.polynomial 43, [92, 12, 63], ⟨56, true, (294247/1000000)⟩⟩, ⟨.polynomial 44, [90, 85, 28], ⟨235, true, (89093/250000)⟩⟩, ⟨.polynomial 45, [91, 31, 77], ⟨123, true, (29233/100000)⟩⟩, ⟨.polynomial 46, [92, 31, 17], ⟨239, true, (345263/1000000)⟩⟩, ⟨.polynomial 47, [90, 88, 20], ⟨245, true, (36627/100000)⟩⟩]
def state5 : List Endpoint := [⟨245, true, (36627/100000)⟩, ⟨239, true, (345263/1000000)⟩, ⟨123, true, (29233/100000)⟩, ⟨235, true, (89093/250000)⟩, ⟨56, true, (294247/1000000)⟩, ⟨45, true, (77629/250000)⟩, ⟨13, true, (148163/500000)⟩, ⟨37, false, (620201/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [91, 87, 20], ⟨247, true, (318289/1000000)⟩⟩, ⟨.polynomial 49, [89, 27, 67], ⟨259, true, (159161/500000)⟩⟩, ⟨.polynomial 50, [89, 88, 17], ⟨278, true, (293607/1000000)⟩⟩, ⟨.polynomial 51, [19, 81, 67], ⟨389, true, (339177/1000000)⟩⟩, ⟨.polynomial 52, [74, 72, 16], ⟨156, true, (284663/1000000)⟩⟩, ⟨.polynomial 53, [27, 70, 69], ⟨189, true, (72783/250000)⟩⟩, ⟨.polynomial 54, [12, 13], ⟨17, true, (29169/250000)⟩⟩, ⟨.polynomial 55, [74, 15], ⟨59, true, (119179/1000000)⟩⟩]
def state6 : List Endpoint := [⟨59, true, (119179/1000000)⟩, ⟨17, true, (29169/250000)⟩, ⟨189, true, (72783/250000)⟩, ⟨156, true, (284663/1000000)⟩, ⟨389, true, (339177/1000000)⟩, ⟨278, true, (293607/1000000)⟩, ⟨259, true, (159161/500000)⟩, ⟨247, true, (318289/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [11, 58], ⟨234, true, (116003/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [71, 100, 32, 111, 107, 102, 91], ⟨368, true, (3757/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [71, 98, 107, 28, 73, 62], ⟨237, false, (570899/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [72, 99, 108, 29, 73, 61], ⟨247, false, (292891/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [73, 100, 109, 30, 112, 15], ⟨357, true, (14701/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [74, 101, 110, 31, 18, 13], ⟨457, true, (94723/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [75, 102, 111, 32, 43, 42, 89], ⟨478, true, (1231/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [75, 101, 110, 117, 29, 14, 0], ⟨467, true, (28341/200000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (28341/200000)⟩, ⟨478, true, (1231/12500)⟩, ⟨457, true, (94723/1000000)⟩, ⟨357, true, (14701/100000)⟩, ⟨247, false, (292891/500000)⟩, ⟨237, false, (570899/1000000)⟩, ⟨368, true, (3757/31250)⟩, ⟨234, true, (116003/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [74, 48, 20, 115, 22, 51], ⟨16, true, (7183/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [74, 97, 0, 116, 26, 100], ⟨346, true, (27557/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [75, 98, 1, 117, 47, 100, 49], ⟨468, true, (101523/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [73, 5, 116, 33, 115, 91, 88], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [71, 100, 54, 114, 20, 104, 97], ⟨456, true, (40259/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [72, 101, 55, 115, 47, 99, 1], ⟨679, true, (20497/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [73, 102, 56, 116, 107, 18, 16], ⟨689, true, (44821/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [12, 102, 110, 117, 126, 29, 16], ⟨16, true, (64989/500000)⟩⟩]
def state8 : List Endpoint := [⟨16, true, (64989/500000)⟩, ⟨689, true, (44821/125000)⟩, ⟨679, true, (20497/200000)⟩, ⟨456, true, (40259/200000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨468, true, (101523/1000000)⟩, ⟨346, true, (27557/250000)⟩, ⟨16, true, (7183/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨16, true, (64989/500000)⟩, ⟨689, true, (44821/125000)⟩, ⟨679, true, (20497/200000)⟩, ⟨456, true, (40259/200000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨468, true, (101523/1000000)⟩, ⟨346, true, (27557/250000)⟩, ⟨467, true, (28341/200000)⟩, ⟨357, true, (14701/100000)⟩, ⟨247, false, (292891/500000)⟩, ⟨368, true, (3757/31250)⟩, ⟨234, true, (116003/1000000)⟩, ⟨59, true, (119179/1000000)⟩, ⟨156, true, (284663/1000000)⟩, ⟨389, true, (339177/1000000)⟩, ⟨278, true, (293607/1000000)⟩, ⟨259, true, (159161/500000)⟩, ⟨247, true, (318289/1000000)⟩, ⟨245, true, (36627/100000)⟩, ⟨239, true, (345263/1000000)⟩, ⟨123, true, (29233/100000)⟩, ⟨235, true, (89093/250000)⟩, ⟨56, true, (294247/1000000)⟩, ⟨25, true, (171943/500000)⟩, ⟨24, true, (72183/250000)⟩, ⟨168, true, (37019/250000)⟩, ⟨369, true, (757/6250)⟩, ⟨178, true, (26283/250000)⟩, ⟨46, true, (25683/250000)⟩, ⟨127, true, (148657/1000000)⟩, ⟨279, true, (66161/500000)⟩, ⟨129, true, (113569/1000000)⟩, ⟨248, true, (108841/1000000)⟩, ⟨148, true, (127563/1000000)⟩, ⟨356, true, (42593/250000)⟩, ⟨15, true, (3503/31250)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨139, false, (83658688837/125000000000)⟩, ⟨359, false, (181077/250000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨125, false, (160629095503/200000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨124, false, (430758315093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨38, false, (280019046867/500000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨34, false, (372430109703/500000000000)⟩, ⟨28, false, (528936484539/1000000000000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨24, false, (635372915151/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨345, true, (75309/500000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 34, 35, 37, 43, 46, 47, 49, 50, 51, 52, 55, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 92, 93, 94, 95, 96, 97, 98, 99, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [50, 3, 82, 84, 83, 16], ⟨269, true, (136443/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [51, 4, 83, 85, 48, 38], ⟨156, false, (661639/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [11, 9, 82, 86, 33, 70, 6], ⟨169, true, (140547/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [51, 70, 33, 20, 89, 78, 17], ⟨378, true, (45639/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [51, 70, 33, 85, 15, 81, 80], ⟨347, true, (160343/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [50, 6, 4, 84, 23, 76, 75], ⟨456, true, (204993/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [51, 68, 36, 21, 24, 77, 76], ⟨457, true, (122047/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [50, 74, 79, 2, 27, 92, 38], ⟨127, true, (179381/1000000)⟩⟩]
def state9 : List Endpoint := [⟨127, true, (179381/1000000)⟩, ⟨457, true, (122047/1000000)⟩, ⟨456, true, (204993/1000000)⟩, ⟨347, true, (160343/1000000)⟩, ⟨378, true, (45639/250000)⟩, ⟨169, true, (140547/1000000)⟩, ⟨156, false, (661639/1000000)⟩, ⟨269, true, (136443/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [48, 71, 80, 16, 81, 21, 5], ⟨167, true, (127259/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [47, 71, 81, 5, 28, 87], ⟨279, true, (70667/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [47, 76, 79, 3, 34, 33, 105], ⟨27, true, (3353/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [48, 77, 80, 4, 39, 33, 11], ⟨67, true, (140719/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [49, 78, 81, 5, 18, 46, 85], ⟨367, true, (108811/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [49, 17, 80, 82, 18, 38, 14], ⟨678, true, (156223/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [12, 5, 78, 80, 91, 90, 20], ⟨347, true, (32971/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [13, 6, 79, 81, 86, 48, 20], ⟨478, true, (6191/62500)⟩⟩]
def state10 : List Endpoint := [⟨478, true, (6191/62500)⟩, ⟨347, true, (32971/200000)⟩, ⟨678, true, (156223/1000000)⟩, ⟨367, true, (108811/1000000)⟩, ⟨67, true, (140719/1000000)⟩, ⟨27, true, (3353/20000)⟩, ⟨279, true, (70667/500000)⟩, ⟨167, true, (127259/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [94, 75], ⟨89, true, (409549/1000000)⟩⟩, ⟨.polynomial 58, [109, 70], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 59, [110, 73], ⟨58, true, (392823/1000000)⟩⟩, ⟨.polynomial 60, [6, 83], ⟨35, true, (708661/1000000)⟩⟩, ⟨.polynomial 61, [100, 22], ⟨249, true, (140467/200000)⟩⟩, ⟨.polynomial 62, [101, 23], ⟨289, true, (140467/200000)⟩⟩, ⟨.polynomial 63, [11, 112, 103], ⟨25, true, (7073/20000)⟩⟩, ⟨.polynomial 64, [114, 23, 96], ⟨13, true, (157989/500000)⟩⟩]
def state11 : List Endpoint := [⟨13, true, (157989/500000)⟩, ⟨25, true, (7073/20000)⟩, ⟨289, true, (140467/200000)⟩, ⟨249, true, (140467/200000)⟩, ⟨35, true, (708661/1000000)⟩, ⟨58, true, (392823/1000000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨89, true, (409549/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨13, true, (157989/500000)⟩, ⟨25, true, (7073/20000)⟩, ⟨289, true, (140467/200000)⟩, ⟨249, true, (140467/200000)⟩, ⟨35, true, (708661/1000000)⟩, ⟨58, true, (392823/1000000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨89, true, (409549/1000000)⟩, ⟨478, true, (6191/62500)⟩, ⟨347, true, (32971/200000)⟩, ⟨678, true, (156223/1000000)⟩, ⟨67, true, (140719/1000000)⟩, ⟨279, true, (70667/500000)⟩, ⟨167, true, (127259/1000000)⟩, ⟨127, true, (179381/1000000)⟩, ⟨457, true, (122047/1000000)⟩, ⟨456, true, (204993/1000000)⟩, ⟨378, true, (45639/250000)⟩, ⟨269, true, (136443/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨468, true, (101523/1000000)⟩, ⟨467, true, (28341/200000)⟩, ⟨357, true, (14701/100000)⟩, ⟨368, true, (3757/31250)⟩, ⟨59, true, (119179/1000000)⟩, ⟨235, true, (89093/250000)⟩, ⟨369, true, (757/6250)⟩, ⟨178, true, (26283/250000)⟩, ⟨129, true, (113569/1000000)⟩, ⟨248, true, (108841/1000000)⟩, ⟨15, true, (3503/31250)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨139, false, (83658688837/125000000000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨124, false, (430758315093/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨34, false, (372430109703/500000000000)⟩, ⟨28, false, (528936484539/1000000000000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨24, false, (635372915151/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨345, true, (75309/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 23, 28, 29, 31, 32, 34, 36, 45, 50, 51, 55, 56, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [80, 77, 23], ⟨38, true, (19139/62500)⟩⟩, ⟨.polynomial 66, [80, 12, 57], ⟨56, true, (326719/1000000)⟩⟩, ⟨.polynomial 67, [78, 20, 28], ⟨239, true, (350563/1000000)⟩⟩, ⟨.polynomial 0, [76, 75, 19], ⟨245, true, (390993/1000000)⟩⟩, ⟨.polynomial 68, [77, 74, 25], ⟨247, true, (65541/200000)⟩⟩, ⟨.polynomial 69, [76, 19, 63], ⟨125, true, (365381/1000000)⟩⟩, ⟨.polynomial 70, [77, 18, 61], ⟨259, true, (163667/500000)⟩⟩, ⟨.polynomial 71, [77, 76, 17], ⟨278, true, (342223/1000000)⟩⟩]
def state12 : List Endpoint := [⟨278, true, (342223/1000000)⟩, ⟨259, true, (163667/500000)⟩, ⟨125, true, (365381/1000000)⟩, ⟨247, true, (65541/200000)⟩, ⟨245, true, (390993/1000000)⟩, ⟨239, true, (350563/1000000)⟩, ⟨56, true, (326719/1000000)⟩, ⟨38, true, (19139/62500)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [30, 71, 63], ⟨359, true, (33301/100000)⟩⟩, ⟨.polynomial 73, [26, 72, 63], ⟨389, true, (92139/250000)⟩⟩, ⟨.polynomial 74, [25, 70, 68], ⟨145, true, (308047/1000000)⟩⟩, ⟨.polynomial 75, [71, 70, 30], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 76, [70, 68, 25], ⟨156, true, (313259/1000000)⟩⟩, ⟨.polynomial 77, [40, 32, 67], ⟨189, true, (316201/1000000)⟩⟩, ⟨.polynomial 78, [14, 12, 94, 44, 63], ⟨16, true, (16727/125000)⟩⟩, ⟨.polynomial 2, [19, 93, 15, 39, 62], ⟨15, true, (32073/250000)⟩⟩]
def state13 : List Endpoint := [⟨15, true, (32073/250000)⟩, ⟨16, true, (16727/125000)⟩, ⟨189, true, (316201/1000000)⟩, ⟨156, true, (313259/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨145, true, (308047/1000000)⟩, ⟨389, true, (92139/250000)⟩, ⟨359, true, (33301/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 79, [16, 23, 15, 94, 63], ⟨18, true, (48897/250000)⟩⟩, ⟨.polynomial 3, [100, 19, 98, 45, 57], ⟨29, true, (29067/250000)⟩⟩, ⟨.polynomial 5, [92, 90, 91, 12, 61], ⟨126, true, (57487/500000)⟩⟩, ⟨.polynomial 6, [92, 12, 22, 91, 62], ⟨269, true, (138781/1000000)⟩⟩, ⟨.polynomial 7, [24, 86, 19, 88, 70], ⟨358, true, (150401/1000000)⟩⟩, ⟨.polynomial 8, [27, 85, 101, 88, 69], ⟨346, true, (56437/500000)⟩⟩, ⟨.polynomial 9, [26, 86, 102, 87, 70], ⟨356, true, (172531/1000000)⟩⟩, ⟨.polynomial 11, [52, 84, 26, 85, 66], ⟨489, true, (27333/250000)⟩⟩]
def state14 : List Endpoint := [⟨489, true, (27333/250000)⟩, ⟨356, true, (172531/1000000)⟩, ⟨346, true, (56437/500000)⟩, ⟨358, true, (150401/1000000)⟩, ⟨269, true, (138781/1000000)⟩, ⟨126, true, (57487/500000)⟩, ⟨29, true, (29067/250000)⟩, ⟨18, true, (48897/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 12, [91, 86, 90, 13, 62], ⟨148, true, (13269/100000)⟩⟩, ⟨.polynomial 14, [29, 96, 104, 50, 77], ⟨357, true, (74531/500000)⟩⟩, ⟨.polynomial 80, [30, 83, 10, 17, 62], ⟨59, true, (12789/100000)⟩⟩, ⟨.polynomial 15, [27, 15, 105, 94, 61], ⟨14, true, (205199/1000000)⟩⟩, ⟨.polynomial 16, [27, 90, 33, 94, 63], ⟨48, true, (26033/200000)⟩⟩, ⟨.polynomial 17, [104, 5, 31, 95, 62], ⟨248, true, (55191/500000)⟩⟩, ⟨.polynomial 18, [12, 18, 108, 33, 75], ⟨129, true, (120599/1000000)⟩⟩, ⟨.polynomial 19, [28, 85, 33, 94, 64], ⟨279, true, (35797/250000)⟩⟩]
def state15 : List Endpoint := [⟨279, true, (35797/250000)⟩, ⟨129, true, (120599/1000000)⟩, ⟨248, true, (55191/500000)⟩, ⟨48, true, (26033/200000)⟩, ⟨14, true, (205199/1000000)⟩, ⟨59, true, (12789/100000)⟩, ⟨357, true, (74531/500000)⟩, ⟨148, true, (13269/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 24, [52, 14, 109, 35, 3, 12, 71], ⟨46, true, (13599/125000)⟩⟩, ⟨.polynomial 81, [21, 109, 2, 11, 36, 97, 75], ⟨369, true, (124441/1000000)⟩⟩, ⟨.polynomial 82, [4, 0, 10, 110, 37, 57, 73], ⟨346, true, (123829/1000000)⟩⟩, ⟨.polynomial 28, [21, 111, 37, 99, 4, 58, 75], ⟨369, true, (26183/200000)⟩⟩, ⟨.polynomial 29, [37, 96, 107, 8, 115, 110, 68], ⟨27, true, (87459/500000)⟩⟩, ⟨.polynomial 33, [41, 97, 21, 46, 37, 52, 73], ⟨47, true, (73947/500000)⟩⟩, ⟨.polynomial 83, [113, 97, 28, 33, 35, 46, 77], ⟨347, true, (93809/500000)⟩⟩, ⟨.polynomial 84, [9, 94, 15, 110, 41, 54, 80], ⟨578, true, (60663/500000)⟩⟩]
def state16 : List Endpoint := [⟨578, true, (60663/500000)⟩, ⟨347, true, (93809/500000)⟩, ⟨47, true, (73947/500000)⟩, ⟨27, true, (87459/500000)⟩, ⟨369, true, (26183/200000)⟩, ⟨346, true, (123829/1000000)⟩, ⟨369, true, (124441/1000000)⟩, ⟨46, true, (13599/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨578, true, (60663/500000)⟩, ⟨347, true, (93809/500000)⟩, ⟨47, true, (73947/500000)⟩, ⟨27, true, (87459/500000)⟩, ⟨369, true, (26183/200000)⟩, ⟨346, true, (123829/1000000)⟩, ⟨46, true, (13599/125000)⟩, ⟨279, true, (35797/250000)⟩, ⟨129, true, (120599/1000000)⟩, ⟨248, true, (55191/500000)⟩, ⟨48, true, (26033/200000)⟩, ⟨59, true, (12789/100000)⟩, ⟨357, true, (74531/500000)⟩, ⟨148, true, (13269/100000)⟩, ⟨489, true, (27333/250000)⟩, ⟨356, true, (172531/1000000)⟩, ⟨358, true, (150401/1000000)⟩, ⟨269, true, (138781/1000000)⟩, ⟨126, true, (57487/500000)⟩, ⟨18, true, (48897/250000)⟩, ⟨15, true, (32073/250000)⟩, ⟨16, true, (16727/125000)⟩, ⟨156, true, (313259/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨145, true, (308047/1000000)⟩, ⟨389, true, (92139/250000)⟩, ⟨278, true, (342223/1000000)⟩, ⟨247, true, (65541/200000)⟩, ⟨245, true, (390993/1000000)⟩, ⟨56, true, (326719/1000000)⟩, ⟨38, true, (19139/62500)⟩, ⟨13, true, (157989/500000)⟩, ⟨289, true, (140467/200000)⟩, ⟨249, true, (140467/200000)⟩, ⟨35, true, (708661/1000000)⟩, ⟨58, true, (392823/1000000)⟩, ⟨89, true, (409549/1000000)⟩, ⟨67, true, (140719/1000000)⟩, ⟨127, true, (179381/1000000)⟩, ⟨457, true, (122047/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨139, false, (83658688837/125000000000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨28, false, (528936484539/1000000000000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨24, false, (635372915151/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨345, true, (75309/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 27, 28, 29, 30, 32, 35, 36, 38, 39, 40, 42, 43, 44, 45, 47, 51, 54, 55, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 34, [16, 21, 35, 72, 30, 22, 58], ⟨168, true, (179643/1000000)⟩⟩, ⟨.polynomial 85, [10, 41, 15, 39, 33, 69, 52], ⟨178, true, (22393/200000)⟩⟩, ⟨.polynomial 86, [36, 42, 22, 73, 33, 65, 48], ⟨79, true, (147151/1000000)⟩⟩, ⟨.polynomial 37, [6, 90, 82], ⟨25, true, (180459/500000)⟩⟩, ⟨.polynomial 41, [92, 25, 76], ⟨13, true, (39977/125000)⟩⟩, ⟨.polynomial 44, [89, 85, 20], ⟨235, true, (358531/1000000)⟩⟩, ⟨.polynomial 45, [90, 24, 78], ⟨123, true, (150487/500000)⟩⟩, ⟨.polynomial 46, [91, 24, 11], ⟨239, true, (45337/125000)⟩⟩]
def state17 : List Endpoint := [⟨239, true, (45337/125000)⟩, ⟨123, true, (150487/500000)⟩, ⟨235, true, (358531/1000000)⟩, ⟨13, true, (39977/125000)⟩, ⟨25, true, (180459/500000)⟩, ⟨79, true, (147151/1000000)⟩, ⟨178, true, (22393/200000)⟩, ⟨168, true, (179643/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [87, 15, 71], ⟨259, true, (82297/250000)⟩⟩, ⟨.polynomial 87, [21, 80, 72], ⟨359, true, (167531/500000)⟩⟩, ⟨.polynomial 53, [8, 50, 72], ⟨189, true, (161517/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [72, 92, 17, 101, 41, 94, 85], ⟨368, true, (124209/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [72, 91, 99, 15, 46, 6], ⟨357, true, (37341/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [73, 92, 100, 16, 23, 22, 83], ⟨478, true, (50317/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 91, 99, 104, 16, 41, 0], ⟨467, true, (37217/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [73, 30, 44, 103, 10, 35], ⟨16, true, (27413/200000)⟩⟩]
def state18 : List Endpoint := [⟨16, true, (27413/200000)⟩, ⟨467, true, (37217/250000)⟩, ⟨478, true, (50317/500000)⟩, ⟨357, true, (37341/250000)⟩, ⟨368, true, (124209/1000000)⟩, ⟨189, true, (161517/500000)⟩, ⟨359, true, (167531/500000)⟩, ⟨259, true, (82297/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [74, 31, 45, 104, 72, 6], ⟨369, false, (18583/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [74, 89, 1, 105, 75, 37], ⟨56, false, (290171/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [75, 90, 2, 106, 28, 92, 31], ⟨468, true, (104317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [76, 91, 3, 107, 16, 90, 59], ⟨679, true, (20933/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [75, 59, 107, 22, 106, 43, 85], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 85, 58, 108, 31, 91, 2], ⟨478, true, (100769/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [75, 94, 40, 106, 50, 98, 46], ⟨456, true, (3269/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [76, 95, 41, 107, 55, 48, 12], ⟨689, true, (387197/1000000)⟩⟩]
def state19 : List Endpoint := [⟨689, true, (387197/1000000)⟩, ⟨456, true, (3269/15625)⟩, ⟨478, true, (100769/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨679, true, (20933/200000)⟩, ⟨468, true, (104317/1000000)⟩, ⟨56, false, (290171/500000)⟩, ⟨369, false, (18583/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [76, 1, 104, 105, 57, 15], ⟨269, true, (139031/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [76, 92, 32, 52, 108, 99, 50], ⟨378, true, (196209/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [75, 2, 1, 103, 54, 96, 95], ⟨456, true, (56219/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [76, 89, 34, 53, 55, 97, 96], ⟨457, true, (4987/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [75, 95, 99, 29, 21, 110, 36], ⟨127, true, (185767/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [72, 91, 100, 3, 21, 61], ⟨279, true, (72419/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [72, 96, 98, 2, 36, 59, 14], ⟨67, true, (2368/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [73, 97, 99, 3, 36, 46, 103], ⟨367, true, (55723/500000)⟩⟩]
def state20 : List Endpoint := [⟨367, true, (55723/500000)⟩, ⟨67, true, (2368/15625)⟩, ⟨279, true, (72419/500000)⟩, ⟨127, true, (185767/1000000)⟩, ⟨457, true, (4987/40000)⟩, ⟨456, true, (56219/250000)⟩, ⟨378, true, (196209/1000000)⟩, ⟨269, true, (139031/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨367, true, (55723/500000)⟩, ⟨67, true, (2368/15625)⟩, ⟨279, true, (72419/500000)⟩, ⟨127, true, (185767/1000000)⟩, ⟨457, true, (4987/40000)⟩, ⟨456, true, (56219/250000)⟩, ⟨378, true, (196209/1000000)⟩, ⟨269, true, (139031/1000000)⟩, ⟨689, true, (387197/1000000)⟩, ⟨478, true, (100769/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨679, true, (20933/200000)⟩, ⟨468, true, (104317/1000000)⟩, ⟨369, false, (18583/50000)⟩, ⟨16, true, (27413/200000)⟩, ⟨467, true, (37217/250000)⟩, ⟨357, true, (37341/250000)⟩, ⟨368, true, (124209/1000000)⟩, ⟨189, true, (161517/500000)⟩, ⟨235, true, (358531/1000000)⟩, ⟨25, true, (180459/500000)⟩, ⟨79, true, (147151/1000000)⟩, ⟨178, true, (22393/200000)⟩, ⟨168, true, (179643/1000000)⟩, ⟨578, true, (60663/500000)⟩, ⟨347, true, (93809/500000)⟩, ⟨369, true, (26183/200000)⟩, ⟨129, true, (120599/1000000)⟩, ⟨248, true, (55191/500000)⟩, ⟨48, true, (26033/200000)⟩, ⟨59, true, (12789/100000)⟩, ⟨18, true, (48897/250000)⟩, ⟨15, true, (32073/250000)⟩, ⟨89, true, (409549/1000000)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨139, false, (83658688837/125000000000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨28, false, (528936484539/1000000000000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨24, false, (635372915151/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 26, 28, 29, 30, 31, 32, 33, 36, 40, 41, 42, 43, 51, 52, 68, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [34, 10, 60, 61, 29, 31, 33], ⟨78, true, (19229/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [35, 11, 61, 62, 13, 24, 9], ⟨678, true, (21107/125000)⟩⟩, ⟨.polynomial 88, [20, 38], ⟨139, true, (203599/1000000)⟩⟩, ⟨.polynomial 60, [3, 60], ⟨35, true, (11114/15625)⟩⟩, ⟨.polynomial 61, [74, 15], ⟨249, true, (140903/200000)⟩⟩, ⟨.polynomial 62, [75, 16], ⟨289, true, (140903/200000)⟩⟩, ⟨.polynomial 64, [86, 20, 71], ⟨13, true, (64613/200000)⟩⟩, ⟨.polynomial 65, [87, 84, 24], ⟨38, true, (310209/1000000)⟩⟩]
def state21 : List Endpoint := [⟨38, true, (310209/1000000)⟩, ⟨13, true, (64613/200000)⟩, ⟨289, true, (140903/200000)⟩, ⟨249, true, (140903/200000)⟩, ⟨35, true, (11114/15625)⟩, ⟨139, true, (203599/1000000)⟩, ⟨678, true, (21107/125000)⟩, ⟨78, true, (19229/100000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 66, [87, 9, 65], ⟨56, true, (21097/62500)⟩⟩, ⟨.polynomial 89, [88, 8, 33], ⟨58, true, (50827/125000)⟩⟩, ⟨.polynomial 90, [9, 31, 65], ⟨89, true, (432441/1000000)⟩⟩, ⟨.polynomial 67, [87, 18, 37], ⟨239, true, (181473/500000)⟩⟩, ⟨.polynomial 0, [85, 84, 17], ⟨245, true, (102719/250000)⟩⟩, ⟨.polynomial 68, [86, 83, 28], ⟨247, true, (83717/250000)⟩⟩, ⟨.polynomial 69, [85, 17, 73], ⟨125, true, (371767/1000000)⟩⟩, ⟨.polynomial 70, [86, 17, 71], ⟨259, true, (165419/500000)⟩⟩]
def state22 : List Endpoint := [⟨259, true, (165419/500000)⟩, ⟨125, true, (371767/1000000)⟩, ⟨247, true, (83717/250000)⟩, ⟨245, true, (102719/250000)⟩, ⟨239, true, (181473/500000)⟩, ⟨89, true, (432441/1000000)⟩, ⟨58, true, (50827/125000)⟩, ⟨56, true, (21097/62500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 71, [86, 85, 14], ⟨278, true, (44357/125000)⟩⟩, ⟨.polynomial 72, [33, 81, 73], ⟨359, true, (83841/250000)⟩⟩, ⟨.polynomial 73, [24, 82, 73], ⟨389, true, (382209/1000000)⟩⟩, ⟨.polynomial 74, [23, 80, 78], ⟨145, true, (12427/40000)⟩⟩, ⟨.polynomial 75, [81, 80, 30], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 77, [43, 31, 76], ⟨189, true, (326413/1000000)⟩⟩, ⟨.polynomial 78, [15, 13, 102, 54, 73], ⟨16, true, (28487/200000)⟩⟩, ⟨.polynomial 2, [19, 101, 16, 53, 72], ⟨15, true, (16641/125000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (16641/125000)⟩, ⟨16, true, (28487/200000)⟩, ⟨189, true, (326413/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨145, true, (12427/40000)⟩, ⟨389, true, (382209/1000000)⟩, ⟨359, true, (83841/250000)⟩, ⟨278, true, (44357/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 3, [107, 18, 105, 51, 67], ⟨29, true, (59431/500000)⟩⟩, ⟨.polynomial 5, [99, 97, 98, 10, 70], ⟨126, true, (23167/200000)⟩⟩, ⟨.polynomial 6, [99, 10, 21, 98, 71], ⟨269, true, (139547/1000000)⟩⟩, ⟨.polynomial 9, [23, 92, 107, 93, 77], ⟨356, true, (172919/1000000)⟩⟩, ⟨.polynomial 11, [56, 90, 23, 91, 73], ⟨489, true, (109833/1000000)⟩⟩, ⟨.polynomial 12, [97, 92, 96, 9, 70], ⟨148, true, (66577/500000)⟩⟩, ⟨.polynomial 14, [26, 101, 109, 49, 83], ⟨357, true, (149733/1000000)⟩⟩, ⟨.polynomial 80, [27, 89, 7, 13, 70], ⟨59, true, (32611/250000)⟩⟩]
def state24 : List Endpoint := [⟨59, true, (32611/250000)⟩, ⟨357, true, (149733/1000000)⟩, ⟨148, true, (66577/500000)⟩, ⟨489, true, (109833/1000000)⟩, ⟨356, true, (172919/1000000)⟩, ⟨269, true, (139547/1000000)⟩, ⟨126, true, (23167/200000)⟩, ⟨29, true, (59431/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 15, [25, 11, 110, 100, 69], ⟨14, true, (4201/20000)⟩⟩, ⟨.polynomial 16, [25, 96, 23, 100, 71], ⟨48, true, (5339/40000)⟩⟩, ⟨.polynomial 17, [109, 5, 28, 101, 70], ⟨248, true, (110747/1000000)⟩⟩, ⟨.polynomial 18, [10, 14, 113, 30, 82], ⟨129, true, (30567/250000)⟩⟩, ⟨.polynomial 19, [24, 91, 30, 100, 72], ⟨279, true, (145169/1000000)⟩⟩, ⟨.polynomial 91, [32, 92, 0, 8, 79], ⟨479, true, (93109/1000000)⟩⟩, ⟨.polynomial 24, [50, 13, 115, 33, 4, 11, 80], ⟨46, true, (55173/500000)⟩⟩, ⟨.polynomial 92, [17, 119, 28, 104, 117, 56, 52], ⟨18, true, (220967/1000000)⟩⟩]
def state25 : List Endpoint := [⟨18, true, (220967/1000000)⟩, ⟨46, true, (55173/500000)⟩, ⟨479, true, (93109/1000000)⟩, ⟨279, true, (145169/1000000)⟩, ⟨129, true, (30567/250000)⟩, ⟨248, true, (110747/1000000)⟩, ⟨48, true, (5339/40000)⟩, ⟨14, true, (4201/20000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨18, true, (220967/1000000)⟩, ⟨46, true, (55173/500000)⟩, ⟨479, true, (93109/1000000)⟩, ⟨279, true, (145169/1000000)⟩, ⟨129, true, (30567/250000)⟩, ⟨248, true, (110747/1000000)⟩, ⟨48, true, (5339/40000)⟩, ⟨14, true, (4201/20000)⟩, ⟨59, true, (32611/250000)⟩, ⟨357, true, (149733/1000000)⟩, ⟨148, true, (66577/500000)⟩, ⟨489, true, (109833/1000000)⟩, ⟨356, true, (172919/1000000)⟩, ⟨269, true, (139547/1000000)⟩, ⟨126, true, (23167/200000)⟩, ⟨15, true, (16641/125000)⟩, ⟨16, true, (28487/200000)⟩, ⟨189, true, (326413/1000000)⟩, ⟨389, true, (382209/1000000)⟩, ⟨278, true, (44357/125000)⟩, ⟨247, true, (83717/250000)⟩, ⟨245, true, (102719/250000)⟩, ⟨239, true, (181473/500000)⟩, ⟨56, true, (21097/62500)⟩, ⟨38, true, (310209/1000000)⟩, ⟨13, true, (64613/200000)⟩, ⟨289, true, (140903/200000)⟩, ⟨249, true, (140903/200000)⟩, ⟨35, true, (11114/15625)⟩, ⟨139, true, (203599/1000000)⟩, ⟨78, true, (19229/100000)⟩, ⟨67, true, (2368/15625)⟩, ⟨127, true, (185767/1000000)⟩, ⟨457, true, (4987/40000)⟩, ⟨456, true, (56219/250000)⟩, ⟨689, true, (387197/1000000)⟩, ⟨478, true, (100769/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨368, true, (124209/1000000)⟩, ⟨25, true, (180459/500000)⟩, ⟨347, true, (93809/500000)⟩, ⟨369, true, (26183/200000)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨28, false, (528936484539/1000000000000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨24, false, (635372915151/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 23, 26, 27, 28, 31, 32, 33, 34, 35, 36, 37, 39, 41, 43, 44, 45, 48, 49, 50, 57, 60, 65, 66, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 82, [5, 41, 11, 82, 27, 38, 49], ⟨346, true, (64131/500000)⟩⟩, ⟨.polynomial 28, [18, 83, 27, 72, 5, 39, 51], ⟨369, true, (133121/1000000)⟩⟩, ⟨.polynomial 29, [41, 69, 79, 9, 87, 82, 45], ⟨27, true, (11059/62500)⟩⟩, ⟨.polynomial 33, [31, 70, 18, 43, 28, 36, 49], ⟨47, true, (154707/1000000)⟩⟩, ⟨.polynomial 83, [85, 6, 22, 24, 26, 40, 53], ⟨347, true, (39597/200000)⟩⟩, ⟨.polynomial 84, [10, 68, 16, 82, 31, 38, 56], ⟨578, true, (61919/500000)⟩⟩, ⟨.polynomial 85, [11, 43, 17, 38, 32, 73, 57], ⟨178, true, (113579/1000000)⟩⟩, ⟨.polynomial 93, [32, 42, 36, 90, 91, 45, 63], ⟨168, true, (7709/40000)⟩⟩]
def state26 : List Endpoint := [⟨168, true, (7709/40000)⟩, ⟨178, true, (113579/1000000)⟩, ⟨578, true, (61919/500000)⟩, ⟨347, true, (39597/200000)⟩, ⟨47, true, (154707/1000000)⟩, ⟨27, true, (11059/62500)⟩, ⟨369, true, (133121/1000000)⟩, ⟨346, true, (64131/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 86, [36, 45, 23, 78, 33, 71, 54], ⟨79, true, (151653/1000000)⟩⟩, ⟨.polynomial 37, [6, 94, 86], ⟨25, true, (5671/15625)⟩⟩, ⟨.polynomial 38, [96, 11, 9], ⟨34, true, (41451/125000)⟩⟩, ⟨.polynomial 41, [97, 27, 82], ⟨13, true, (65687/200000)⟩⟩, ⟨.polynomial 94, [8, 3, 14], ⟨49, true, (399469/1000000)⟩⟩, ⟨.polynomial 95, [43, 4, 75], ⟨89, true, (436943/1000000)⟩⟩, ⟨.polynomial 44, [96, 92, 26], ⟨235, true, (358919/1000000)⟩⟩, ⟨.polynomial 45, [97, 29, 86], ⟨123, true, (60367/200000)⟩⟩]
def state27 : List Endpoint := [⟨123, true, (60367/200000)⟩, ⟨235, true, (358919/1000000)⟩, ⟨89, true, (436943/1000000)⟩, ⟨49, true, (399469/1000000)⟩, ⟨13, true, (65687/200000)⟩, ⟨34, true, (41451/125000)⟩, ⟨25, true, (5671/15625)⟩, ⟨79, true, (151653/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 46, [98, 29, 14], ⟨239, true, (91417/250000)⟩⟩, ⟨.polynomial 49, [94, 20, 80], ⟨259, true, (331169/1000000)⟩⟩, ⟨.polynomial 87, [27, 88, 81], ⟨359, true, (335733/1000000)⟩⟩, ⟨.polynomial 96, [86, 21, 56], ⟨149, true, (307557/1000000)⟩⟩, ⟨.polynomial 53, [13, 57, 82], ⟨189, true, (328027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [82, 100, 22, 109, 45, 102, 94], ⟨368, true, (124793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [82, 99, 107, 19, 50, 7], ⟨357, true, (149787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [83, 100, 108, 20, 29, 28, 92], ⟨478, true, (25287/250000)⟩⟩]
def state28 : List Endpoint := [⟨478, true, (25287/250000)⟩, ⟨357, true, (149787/1000000)⟩, ⟨368, true, (124793/1000000)⟩, ⟨189, true, (328027/1000000)⟩, ⟨149, true, (307557/1000000)⟩, ⟨359, true, (335733/1000000)⟩, ⟨259, true, (331169/1000000)⟩, ⟨239, true, (91417/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 99, 107, 112, 20, 44, 0], ⟨467, true, (75829/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [83, 37, 48, 111, 13, 40], ⟨16, true, (145099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [84, 38, 49, 112, 82, 7], ⟨369, false, (361291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [84, 98, 1, 113, 85, 42], ⟨56, false, (57963/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [85, 99, 2, 114, 34, 101, 38], ⟨468, true, (13109/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [86, 100, 3, 115, 20, 99, 66], ⟨679, true, (4233/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [85, 63, 115, 26, 114, 10, 95], ⟨179, true, (60959/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 95, 62, 116, 37, 100, 2], ⟨478, true, (50699/500000)⟩⟩]
def state29 : List Endpoint := [⟨478, true, (50699/500000)⟩, ⟨179, true, (60959/500000)⟩, ⟨679, true, (4233/40000)⟩, ⟨468, true, (13109/125000)⟩, ⟨56, false, (57963/100000)⟩, ⟨369, false, (361291/1000000)⟩, ⟨16, true, (145099/1000000)⟩, ⟨467, true, (75829/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [85, 103, 46, 114, 58, 50, 11], ⟨689, true, (196713/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [85, 67, 111, 112, 60, 15], ⟨269, true, (17449/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [85, 36, 37, 54, 115, 107, 52], ⟨378, true, (203691/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [84, 2, 1, 110, 56, 104, 103], ⟨456, true, (117969/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [85, 98, 39, 55, 57, 105, 104], ⟨457, true, (31697/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [84, 39, 107, 32, 21, 117, 41], ⟨127, true, (93583/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [82, 100, 108, 3, 21, 64], ⟨279, true, (145539/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [82, 105, 106, 2, 28, 67, 27], ⟨37, true, (196479/500000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (196479/500000)⟩, ⟨279, true, (145539/1000000)⟩, ⟨127, true, (93583/500000)⟩, ⟨457, true, (31697/250000)⟩, ⟨456, true, (117969/500000)⟩, ⟨378, true, (203691/1000000)⟩, ⟨269, true, (17449/125000)⟩, ⟨689, true, (196713/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨37, true, (196479/500000)⟩, ⟨279, true, (145539/1000000)⟩, ⟨127, true, (93583/500000)⟩, ⟨457, true, (31697/250000)⟩, ⟨456, true, (117969/500000)⟩, ⟨378, true, (203691/1000000)⟩, ⟨269, true, (17449/125000)⟩, ⟨689, true, (196713/500000)⟩, ⟨478, true, (50699/500000)⟩, ⟨179, true, (60959/500000)⟩, ⟨679, true, (4233/40000)⟩, ⟨468, true, (13109/125000)⟩, ⟨369, false, (361291/1000000)⟩, ⟨16, true, (145099/1000000)⟩, ⟨467, true, (75829/500000)⟩, ⟨357, true, (149787/1000000)⟩, ⟨368, true, (124793/1000000)⟩, ⟨189, true, (328027/1000000)⟩, ⟨235, true, (358919/1000000)⟩, ⟨89, true, (436943/1000000)⟩, ⟨49, true, (399469/1000000)⟩, ⟨25, true, (5671/15625)⟩, ⟨79, true, (151653/1000000)⟩, ⟨168, true, (7709/40000)⟩, ⟨178, true, (113579/1000000)⟩, ⟨578, true, (61919/500000)⟩, ⟨347, true, (39597/200000)⟩, ⟨369, true, (133121/1000000)⟩, ⟨346, true, (64131/500000)⟩, ⟨18, true, (220967/1000000)⟩, ⟨46, true, (55173/500000)⟩, ⟨479, true, (93109/1000000)⟩, ⟨129, true, (30567/250000)⟩, ⟨248, true, (110747/1000000)⟩, ⟨48, true, (5339/40000)⟩, ⟨59, true, (32611/250000)⟩, ⟨356, true, (172919/1000000)⟩, ⟨15, true, (16641/125000)⟩, ⟨56, true, (21097/62500)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨28, false, (528936484539/1000000000000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨24, false, (635372915151/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 25, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42, 44, 45, 46, 48, 52, 55, 63, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [40, 63, 64, 3, 30, 38, 13], ⟨67, true, (156241/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [41, 64, 65, 4, 29, 37, 69], ⟨367, true, (28063/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [41, 11, 33, 66, 36, 31, 21], ⟨78, true, (101967/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [42, 12, 34, 67, 14, 26, 10], ⟨678, true, (172709/1000000)⟩⟩, ⟨.polynomial 88, [21, 45], ⟨139, true, (103373/500000)⟩⟩, ⟨.polynomial 60, [3, 66], ⟨35, true, (356051/500000)⟩⟩, ⟨.polynomial 61, [79, 16], ⟨249, true, (28227/40000)⟩⟩, ⟨.polynomial 62, [80, 17], ⟨289, true, (28227/40000)⟩⟩]
def state31 : List Endpoint := [⟨289, true, (28227/40000)⟩, ⟨249, true, (28227/40000)⟩, ⟨35, true, (356051/500000)⟩, ⟨139, true, (103373/500000)⟩, ⟨678, true, (172709/1000000)⟩, ⟨78, true, (101967/500000)⟩, ⟨367, true, (28063/250000)⟩, ⟨67, true, (156241/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 64, [91, 21, 76], ⟨13, true, (331099/1000000)⟩⟩, ⟨.polynomial 65, [92, 89, 25], ⟨38, true, (310793/1000000)⟩⟩, ⟨.polynomial 66, [92, 9, 71], ⟨56, true, (342241/1000000)⟩⟩, ⟨.polynomial 89, [93, 8, 36], ⟨58, true, (105193/250000)⟩⟩, ⟨.polynomial 90, [9, 34, 71], ⟨89, true, (448587/1000000)⟩⟩, ⟨.polynomial 67, [92, 19, 40], ⟨239, true, (365713/1000000)⟩⟩, ⟨.polynomial 0, [90, 89, 18], ⟨245, true, (210969/500000)⟩⟩, ⟨.polynomial 68, [91, 88, 29], ⟨247, true, (168829/500000)⟩⟩]
def state32 : List Endpoint := [⟨247, true, (168829/500000)⟩, ⟨245, true, (210969/500000)⟩, ⟨239, true, (365713/1000000)⟩, ⟨89, true, (448587/1000000)⟩, ⟨58, true, (105193/250000)⟩, ⟨56, true, (342241/1000000)⟩, ⟨38, true, (310793/1000000)⟩, ⟨13, true, (331099/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 69, [90, 18, 79], ⟨125, true, (186583/500000)⟩⟩, ⟨.polynomial 70, [91, 18, 77], ⟨259, true, (331539/1000000)⟩⟩, ⟨.polynomial 71, [91, 90, 14], ⟨278, true, (358709/1000000)⟩⟩, ⟨.polynomial 72, [34, 86, 79], ⟨359, true, (335787/1000000)⟩⟩, ⟨.polynomial 73, [25, 87, 79], ⟨389, true, (389691/1000000)⟩⟩, ⟨.polynomial 74, [24, 85, 84], ⟨145, true, (78197/250000)⟩⟩, ⟨.polynomial 75, [86, 53, 31], ⟨149, true, (308027/1000000)⟩⟩, ⟨.polynomial 77, [47, 32, 82], ⟨189, true, (328497/1000000)⟩⟩]
def state33 : List Endpoint := [⟨189, true, (328497/1000000)⟩, ⟨149, true, (308027/1000000)⟩, ⟨145, true, (78197/250000)⟩, ⟨389, true, (389691/1000000)⟩, ⟨359, true, (335787/1000000)⟩, ⟨278, true, (358709/1000000)⟩, ⟨259, true, (331539/1000000)⟩, ⟨125, true, (186583/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 78, [15, 13, 107, 61, 79], ⟨16, true, (29597/200000)⟩⟩, ⟨.polynomial 2, [19, 106, 16, 60, 78], ⟨15, true, (67771/500000)⟩⟩, ⟨.polynomial 3, [112, 18, 110, 58, 73], ⟨29, true, (119549/1000000)⟩⟩, ⟨.polynomial 5, [104, 102, 103, 10, 76], ⟨126, true, (116023/1000000)⟩⟩, ⟨.polynomial 6, [104, 10, 21, 103, 77], ⟨269, true, (69899/500000)⟩⟩, ⟨.polynomial 9, [23, 97, 112, 98, 83], ⟨356, true, (173037/1000000)⟩⟩, ⟨.polynomial 11, [63, 95, 23, 96, 79], ⟨489, true, (110039/1000000)⟩⟩, ⟨.polynomial 12, [102, 97, 101, 9, 76], ⟨148, true, (133527/1000000)⟩⟩]
def state34 : List Endpoint := [⟨148, true, (133527/1000000)⟩, ⟨489, true, (110039/1000000)⟩, ⟨356, true, (173037/1000000)⟩, ⟨269, true, (69899/500000)⟩, ⟨126, true, (116023/1000000)⟩, ⟨29, true, (119549/1000000)⟩, ⟨15, true, (67771/500000)⟩, ⟨16, true, (29597/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 14, [26, 106, 114, 50, 89], ⟨357, true, (1499/10000)⟩⟩, ⟨.polynomial 80, [27, 95, 7, 13, 76], ⟨59, true, (4111/31250)⟩⟩, ⟨.polynomial 16, [24, 100, 22, 104, 76], ⟨48, true, (6811/50000)⟩⟩, ⟨.polynomial 17, [113, 4, 27, 105, 76], ⟨248, true, (27733/250000)⟩⟩, ⟨.polynomial 18, [9, 13, 117, 29, 87], ⟨129, true, (122733/1000000)⟩⟩, ⟨.polynomial 19, [23, 96, 29, 104, 78], ⟨279, true, (145703/1000000)⟩⟩, ⟨.polynomial 91, [31, 97, 0, 7, 84], ⟨479, true, (46667/500000)⟩⟩, ⟨.polynomial 24, [50, 12, 119, 32, 4, 10, 85], ⟨46, true, (1736/15625)⟩⟩]
def state35 : List Endpoint := [⟨46, true, (1736/15625)⟩, ⟨479, true, (46667/500000)⟩, ⟨279, true, (145703/1000000)⟩, ⟨129, true, (122733/1000000)⟩, ⟨248, true, (27733/250000)⟩, ⟨48, true, (6811/50000)⟩, ⟨59, true, (4111/31250)⟩, ⟨357, true, (1499/10000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨46, true, (1736/15625)⟩, ⟨479, true, (46667/500000)⟩, ⟨279, true, (145703/1000000)⟩, ⟨129, true, (122733/1000000)⟩, ⟨248, true, (27733/250000)⟩, ⟨48, true, (6811/50000)⟩, ⟨59, true, (4111/31250)⟩, ⟨357, true, (1499/10000)⟩, ⟨148, true, (133527/1000000)⟩, ⟨489, true, (110039/1000000)⟩, ⟨356, true, (173037/1000000)⟩, ⟨269, true, (69899/500000)⟩, ⟨126, true, (116023/1000000)⟩, ⟨15, true, (67771/500000)⟩, ⟨16, true, (29597/200000)⟩, ⟨189, true, (328497/1000000)⟩, ⟨149, true, (308027/1000000)⟩, ⟨389, true, (389691/1000000)⟩, ⟨278, true, (358709/1000000)⟩, ⟨247, true, (168829/500000)⟩, ⟨245, true, (210969/500000)⟩, ⟨239, true, (365713/1000000)⟩, ⟨89, true, (448587/1000000)⟩, ⟨56, true, (342241/1000000)⟩, ⟨38, true, (310793/1000000)⟩, ⟨13, true, (331099/1000000)⟩, ⟨289, true, (28227/40000)⟩, ⟨249, true, (28227/40000)⟩, ⟨35, true, (356051/500000)⟩, ⟨139, true, (103373/500000)⟩, ⟨78, true, (101967/500000)⟩, ⟨67, true, (156241/1000000)⟩, ⟨37, true, (196479/500000)⟩, ⟨127, true, (93583/500000)⟩, ⟨457, true, (31697/250000)⟩, ⟨456, true, (117969/500000)⟩, ⟨689, true, (196713/500000)⟩, ⟨478, true, (50699/500000)⟩, ⟨179, true, (60959/500000)⟩, ⟨369, false, (361291/1000000)⟩, ⟨368, true, (124793/1000000)⟩, ⟨49, true, (399469/1000000)⟩, ⟨25, true, (5671/15625)⟩, ⟨347, true, (39597/200000)⟩, ⟨369, true, (133121/1000000)⟩, ⟨346, true, (64131/500000)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨28, false, (528936484539/1000000000000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨24, false, (635372915151/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 21, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 37, 39, 40, 42, 43, 44, 47, 48, 49, 52, 56, 60, 61, 66, 67, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 97, [16, 90, 88, 45, 41, 75, 39], ⟨14, true, (53783/250000)⟩⟩, ⟨.polynomial 92, [16, 91, 23, 76, 89, 41, 40], ⟨18, true, (29019/125000)⟩⟩, ⟨.polynomial 82, [6, 46, 11, 88, 29, 42, 55], ⟨346, true, (129227/1000000)⟩⟩, ⟨.polynomial 28, [18, 89, 29, 78, 6, 43, 57], ⟨369, true, (133637/1000000)⟩⟩, ⟨.polynomial 29, [46, 75, 85, 3, 93, 88, 51], ⟨27, true, (44533/250000)⟩⟩, ⟨.polynomial 33, [33, 76, 18, 48, 30, 39, 55], ⟨47, true, (79493/500000)⟩⟩, ⟨.polynomial 83, [91, 7, 23, 25, 27, 43, 59], ⟨347, true, (202697/1000000)⟩⟩, ⟨.polynomial 84, [11, 74, 16, 88, 33, 41, 62], ⟨578, true, (125749/1000000)⟩⟩]
def state36 : List Endpoint := [⟨578, true, (125749/1000000)⟩, ⟨347, true, (202697/1000000)⟩, ⟨47, true, (79493/500000)⟩, ⟨27, true, (44533/250000)⟩, ⟨369, true, (133637/1000000)⟩, ⟨346, true, (129227/1000000)⟩, ⟨18, true, (29019/125000)⟩, ⟨14, true, (53783/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 85, [12, 46, 17, 41, 34, 79, 63], ⟨178, true, (114007/1000000)⟩⟩, ⟨.polynomial 93, [34, 45, 38, 96, 97, 49, 69], ⟨168, true, (199563/1000000)⟩⟩, ⟨.polynomial 86, [38, 48, 23, 84, 35, 77, 60], ⟨79, true, (76653/500000)⟩⟩, ⟨.polynomial 37, [6, 100, 92], ⟨25, true, (91033/250000)⟩⟩, ⟨.polynomial 38, [102, 12, 9], ⟨34, true, (333331/1000000)⟩⟩, ⟨.polynomial 41, [103, 27, 88], ⟨13, true, (66797/200000)⟩⟩, ⟨.polynomial 95, [44, 3, 80], ⟨89, true, (1407/3125)⟩⟩, ⟨.polynomial 44, [101, 97, 25], ⟨235, true, (359037/1000000)⟩⟩]
def state37 : List Endpoint := [⟨235, true, (359037/1000000)⟩, ⟨89, true, (1407/3125)⟩, ⟨13, true, (66797/200000)⟩, ⟨34, true, (333331/1000000)⟩, ⟨25, true, (91033/250000)⟩, ⟨79, true, (76653/500000)⟩, ⟨168, true, (199563/1000000)⟩, ⟨178, true, (114007/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 45, [102, 28, 91], ⟨123, true, (302023/1000000)⟩⟩, ⟨.polynomial 46, [103, 28, 13], ⟨239, true, (73287/200000)⟩⟩, ⟨.polynomial 49, [99, 20, 85], ⟨259, true, (331703/1000000)⟩⟩, ⟨.polynomial 87, [26, 93, 86], ⟨359, true, (3359/10000)⟩⟩, ⟨.polynomial 96, [91, 21, 58], ⟨149, true, (77063/250000)⟩⟩, ⟨.polynomial 53, [12, 59, 87], ⟨189, true, (13157/40000)⟩⟩, ⟨.polynomial 98, [45, 81], ⟨46, true, (111403/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [88, 106, 0, 115, 47, 108, 100], ⟨368, true, (62439/500000)⟩⟩]
def state38 : List Endpoint := [⟨368, true, (62439/500000)⟩, ⟨46, true, (111403/1000000)⟩, ⟨189, true, (13157/40000)⟩, ⟨149, true, (77063/250000)⟩, ⟨359, true, (3359/10000)⟩, ⟨259, true, (331703/1000000)⟩, ⟨239, true, (73287/200000)⟩, ⟨123, true, (302023/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [88, 105, 113, 19, 52, 8], ⟨357, true, (37479/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [89, 106, 114, 20, 30, 29, 98], ⟨478, true, (50779/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [89, 105, 113, 118, 20, 45, 0], ⟨467, true, (153167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [89, 37, 50, 117, 13, 40], ⟨16, true, (149413/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [90, 38, 51, 118, 88, 8], ⟨369, false, (356817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [91, 4, 118, 61, 123, 17], ⟨27, true, (44661/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [91, 105, 2, 120, 92, 43], ⟨56, false, (23171/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [92, 106, 3, 121, 36, 108, 39], ⟨468, true, (26333/250000)⟩⟩]
def state39 : List Endpoint := [⟨468, true, (26333/250000)⟩, ⟨56, false, (23171/40000)⟩, ⟨27, true, (44661/250000)⟩, ⟨369, false, (356817/1000000)⟩, ⟨16, true, (149413/1000000)⟩, ⟨467, true, (153167/1000000)⟩, ⟨478, true, (50779/500000)⟩, ⟨357, true, (37479/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨468, true, (26333/250000)⟩, ⟨56, false, (23171/40000)⟩, ⟨27, true, (44661/250000)⟩, ⟨369, false, (356817/1000000)⟩, ⟨16, true, (149413/1000000)⟩, ⟨467, true, (153167/1000000)⟩, ⟨357, true, (37479/250000)⟩, ⟨368, true, (62439/500000)⟩, ⟨46, true, (111403/1000000)⟩, ⟨189, true, (13157/40000)⟩, ⟨149, true, (77063/250000)⟩, ⟨259, true, (331703/1000000)⟩, ⟨239, true, (73287/200000)⟩, ⟨123, true, (302023/1000000)⟩, ⟨235, true, (359037/1000000)⟩, ⟨89, true, (1407/3125)⟩, ⟨13, true, (66797/200000)⟩, ⟨34, true, (333331/1000000)⟩, ⟨79, true, (76653/500000)⟩, ⟨168, true, (199563/1000000)⟩, ⟨178, true, (114007/1000000)⟩, ⟨578, true, (125749/1000000)⟩, ⟨347, true, (202697/1000000)⟩, ⟨47, true, (79493/500000)⟩, ⟨369, true, (133637/1000000)⟩, ⟨346, true, (129227/1000000)⟩, ⟨18, true, (29019/125000)⟩, ⟨479, true, (46667/500000)⟩, ⟨279, true, (145703/1000000)⟩, ⟨129, true, (122733/1000000)⟩, ⟨248, true, (27733/250000)⟩, ⟨48, true, (6811/50000)⟩, ⟨59, true, (4111/31250)⟩, ⟨356, true, (173037/1000000)⟩, ⟨126, true, (116023/1000000)⟩, ⟨15, true, (67771/500000)⟩, ⟨389, true, (389691/1000000)⟩, ⟨278, true, (358709/1000000)⟩, ⟨247, true, (168829/500000)⟩, ⟨245, true, (210969/500000)⟩, ⟨56, true, (342241/1000000)⟩, ⟨289, true, (28227/40000)⟩, ⟨249, true, (28227/40000)⟩, ⟨35, true, (356051/500000)⟩, ⟨67, true, (156241/1000000)⟩, ⟨457, true, (31697/250000)⟩, ⟨456, true, (117969/500000)⟩, ⟨179, true, (60959/500000)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 30, 33, 34, 35, 36, 37, 38, 42, 44, 45, 49, 50, 51, 52, 55, 58, 59, 60, 63, 66, 67, 70, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [63, 75, 4, 90, 18, 74, 47], ⟨679, true, (53069/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [62, 46, 90, 24, 89, 11, 70], ⟨179, true, (30503/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 70, 46, 91, 33, 75, 2], ⟨478, true, (50959/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [62, 78, 37, 89, 44, 39, 12], ⟨689, true, (395589/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [62, 50, 86, 87, 46, 15], ⟨269, true, (6991/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [62, 32, 33, 43, 90, 82, 41], ⟨378, true, (207501/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [61, 2, 1, 85, 45, 79, 78], ⟨456, true, (120863/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [62, 73, 35, 44, 46, 80, 79], ⟨457, true, (31991/250000)⟩⟩]
def state40 : List Endpoint := [⟨457, true, (31991/250000)⟩, ⟨456, true, (120863/500000)⟩, ⟨378, true, (207501/1000000)⟩, ⟨269, true, (6991/50000)⟩, ⟨689, true, (395589/1000000)⟩, ⟨478, true, (50959/500000)⟩, ⟨179, true, (30503/250000)⟩, ⟨679, true, (53069/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [61, 35, 82, 30, 21, 92, 37], ⟨127, true, (93797/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [59, 75, 83, 3, 21, 50], ⟨279, true, (145801/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 80, 81, 2, 27, 53, 26], ⟨37, true, (396791/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [60, 81, 82, 3, 19, 51, 15], ⟨67, true, (19841/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [61, 82, 83, 4, 37, 45, 87], ⟨367, true, (112433/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [61, 11, 40, 84, 44, 39, 28], ⟨78, true, (42029/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [62, 12, 41, 85, 14, 33, 10], ⟨678, true, (43667/250000)⟩⟩, ⟨.polynomial 88, [24, 65], ⟨139, true, (12957/62500)⟩⟩]
def state41 : List Endpoint := [⟨139, true, (12957/62500)⟩, ⟨678, true, (43667/250000)⟩, ⟨78, true, (42029/200000)⟩, ⟨367, true, (112433/1000000)⟩, ⟨67, true, (19841/125000)⟩, ⟨37, true, (396791/1000000)⟩, ⟨279, true, (145801/1000000)⟩, ⟨127, true, (93797/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 60, [3, 84], ⟨35, true, (712283/1000000)⟩⟩, ⟨.polynomial 61, [97, 16], ⟨249, true, (176497/250000)⟩⟩, ⟨.polynomial 62, [98, 17], ⟨289, true, (176497/250000)⟩⟩, ⟨.polynomial 63, [21, 108, 100], ⟨25, true, (91161/250000)⟩⟩, ⟨.polynomial 64, [110, 24, 95], ⟨13, true, (335413/1000000)⟩⟩, ⟨.polynomial 65, [111, 108, 28], ⟨38, true, (155439/500000)⟩⟩, ⟨.polynomial 66, [111, 10, 90], ⟨56, true, (43091/125000)⟩⟩, ⟨.polynomial 89, [112, 9, 44], ⟨58, true, (214447/500000)⟩⟩]
def state42 : List Endpoint := [⟨58, true, (214447/500000)⟩, ⟨56, true, (43091/125000)⟩, ⟨38, true, (155439/500000)⟩, ⟨13, true, (335413/1000000)⟩, ⟨25, true, (91161/250000)⟩, ⟨289, true, (176497/250000)⟩, ⟨249, true, (176497/250000)⟩, ⟨35, true, (712283/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨58, true, (214447/500000)⟩, ⟨56, true, (43091/125000)⟩, ⟨38, true, (155439/500000)⟩, ⟨13, true, (335413/1000000)⟩, ⟨25, true, (91161/250000)⟩, ⟨289, true, (176497/250000)⟩, ⟨249, true, (176497/250000)⟩, ⟨35, true, (712283/1000000)⟩, ⟨139, true, (12957/62500)⟩, ⟨678, true, (43667/250000)⟩, ⟨78, true, (42029/200000)⟩, ⟨67, true, (19841/125000)⟩, ⟨37, true, (396791/1000000)⟩, ⟨279, true, (145801/1000000)⟩, ⟨127, true, (93797/500000)⟩, ⟨457, true, (31991/250000)⟩, ⟨456, true, (120863/500000)⟩, ⟨378, true, (207501/1000000)⟩, ⟨269, true, (6991/50000)⟩, ⟨689, true, (395589/1000000)⟩, ⟨478, true, (50959/500000)⟩, ⟨179, true, (30503/250000)⟩, ⟨468, true, (26333/250000)⟩, ⟨369, false, (356817/1000000)⟩, ⟨467, true, (153167/1000000)⟩, ⟨357, true, (37479/250000)⟩, ⟨368, true, (62439/500000)⟩, ⟨235, true, (359037/1000000)⟩, ⟨79, true, (76653/500000)⟩, ⟨178, true, (114007/1000000)⟩, ⟨347, true, (202697/1000000)⟩, ⟨369, true, (133637/1000000)⟩, ⟨479, true, (46667/500000)⟩, ⟨129, true, (122733/1000000)⟩, ⟨248, true, (27733/250000)⟩, ⟨59, true, (4111/31250)⟩, ⟨15, true, (67771/500000)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 27, 29, 30, 31, 38, 42, 44, 46, 48, 51, 53, 54, 56, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 90, [10, 28, 55], ⟨89, true, (456451/1000000)⟩⟩, ⟨.polynomial 67, [76, 19, 32], ⟨239, true, (366457/1000000)⟩⟩, ⟨.polynomial 0, [74, 73, 18], ⟨245, true, (213863/500000)⟩⟩, ⟨.polynomial 68, [75, 72, 27], ⟨247, true, (339167/1000000)⟩⟩, ⟨.polynomial 69, [74, 18, 63], ⟨125, true, (186797/500000)⟩⟩, ⟨.polynomial 70, [75, 18, 61], ⟨259, true, (331801/1000000)⟩⟩, ⟨.polynomial 71, [75, 74, 15], ⟨278, true, (90167/250000)⟩⟩, ⟨.polynomial 72, [32, 70, 63], ⟨359, true, (83979/250000)⟩⟩]
def state43 : List Endpoint := [⟨359, true, (83979/250000)⟩, ⟨278, true, (90167/250000)⟩, ⟨259, true, (331801/1000000)⟩, ⟨125, true, (186797/500000)⟩, ⟨247, true, (339167/1000000)⟩, ⟨245, true, (213863/500000)⟩, ⟨239, true, (366457/1000000)⟩, ⟨89, true, (456451/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 73, [25, 71, 63], ⟨389, true, (393501/1000000)⟩⟩, ⟨.polynomial 74, [24, 69, 68], ⟨145, true, (78491/250000)⟩⟩, ⟨.polynomial 75, [70, 42, 31], ⟨149, true, (154173/500000)⟩⟩, ⟨.polynomial 77, [40, 32, 66], ⟨189, true, (329019/1000000)⟩⟩, ⟨.polynomial 99, [94, 90, 16, 24, 65], ⟨27, true, (180527/1000000)⟩⟩, ⟨.polynomial 78, [16, 14, 92, 49, 66], ⟨16, true, (15097/100000)⟩⟩, ⟨.polynomial 2, [21, 91, 17, 49, 65], ⟨15, true, (1709/12500)⟩⟩, ⟨.polynomial 3, [96, 20, 95, 48, 60], ⟨29, true, (5987/50000)⟩⟩]
def state44 : List Endpoint := [⟨29, true, (5987/50000)⟩, ⟨15, true, (1709/12500)⟩, ⟨16, true, (15097/100000)⟩, ⟨27, true, (180527/1000000)⟩, ⟨189, true, (329019/1000000)⟩, ⟨149, true, (154173/500000)⟩, ⟨145, true, (78491/250000)⟩, ⟨389, true, (393501/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 5, [89, 87, 88, 11, 63], ⟨126, true, (116081/1000000)⟩⟩, ⟨.polynomial 6, [89, 11, 23, 88, 64], ⟨269, true, (1119/8000)⟩⟩, ⟨.polynomial 9, [25, 82, 97, 83, 70], ⟨356, true, (21633/125000)⟩⟩, ⟨.polynomial 11, [53, 80, 25, 81, 66], ⟨489, true, (55053/500000)⟩⟩, ⟨.polynomial 12, [87, 82, 86, 10, 63], ⟨148, true, (26747/200000)⟩⟩, ⟨.polynomial 14, [28, 91, 99, 48, 75], ⟨357, true, (74971/500000)⟩⟩, ⟨.polynomial 80, [29, 80, 7, 14, 63], ⟨59, true, (132059/1000000)⟩⟩, ⟨.polynomial 16, [25, 85, 23, 89, 63], ⟨48, true, (34437/250000)⟩⟩]
def state45 : List Endpoint := [⟨48, true, (34437/250000)⟩, ⟨59, true, (132059/1000000)⟩, ⟨357, true, (74971/500000)⟩, ⟨148, true, (26747/200000)⟩, ⟨489, true, (55053/500000)⟩, ⟨356, true, (21633/125000)⟩, ⟨269, true, (1119/8000)⟩, ⟨126, true, (116081/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 17, [98, 4, 29, 90, 63], ⟨248, true, (13873/125000)⟩⟩, ⟨.polynomial 18, [9, 14, 102, 31, 74], ⟨129, true, (30721/250000)⟩⟩, ⟨.polynomial 19, [24, 81, 31, 89, 65], ⟨279, true, (72923/500000)⟩⟩, ⟨.polynomial 91, [33, 82, 0, 7, 71], ⟨479, true, (23349/250000)⟩⟩, ⟨.polynomial 24, [50, 12, 104, 34, 4, 10, 72], ⟨46, true, (2787/25000)⟩⟩, ⟨.polynomial 92, [17, 108, 28, 93, 106, 55, 52], ⟨18, true, (237271/1000000)⟩⟩, ⟨.polynomial 82, [5, 61, 10, 105, 36, 56, 74], ⟨346, true, (6471/50000)⟩⟩, ⟨.polynomial 28, [19, 106, 36, 95, 5, 57, 76], ⟨369, true, (66883/500000)⟩⟩]
def state46 : List Endpoint := [⟨369, true, (66883/500000)⟩, ⟨346, true, (6471/50000)⟩, ⟨18, true, (237271/1000000)⟩, ⟨46, true, (2787/25000)⟩, ⟨479, true, (23349/250000)⟩, ⟨279, true, (72923/500000)⟩, ⟨129, true, (30721/250000)⟩, ⟨248, true, (13873/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 33, [39, 92, 17, 62, 35, 47, 73], ⟨47, true, (161147/1000000)⟩⟩, ⟨.polynomial 83, [107, 5, 24, 29, 31, 53, 77], ⟨347, true, (51289/250000)⟩⟩, ⟨.polynomial 84, [9, 90, 14, 104, 39, 49, 80], ⟨578, true, (31689/250000)⟩⟩, ⟨.polynomial 85, [10, 56, 15, 49, 40, 95, 81], ⟨178, true, (114127/1000000)⟩⟩, ⟨.polynomial 93, [39, 55, 44, 112, 113, 62, 87], ⟨168, true, (202639/1000000)⟩⟩, ⟨.polynomial 86, [44, 58, 22, 100, 40, 93, 78], ⟨79, true, (38503/250000)⟩⟩, ⟨.polynomial 37, [25, 116, 108], ⟨25, true, (366527/1000000)⟩⟩, ⟨.polynomial 38, [118, 10, 8], ⟨34, true, (3339/10000)⟩⟩]
def state47 : List Endpoint := [⟨34, true, (3339/10000)⟩, ⟨25, true, (366527/1000000)⟩, ⟨79, true, (38503/250000)⟩, ⟨168, true, (202639/1000000)⟩, ⟨178, true, (114127/1000000)⟩, ⟨578, true, (31689/250000)⟩, ⟨347, true, (51289/250000)⟩, ⟨47, true, (161147/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨34, true, (3339/10000)⟩, ⟨25, true, (366527/1000000)⟩, ⟨79, true, (38503/250000)⟩, ⟨168, true, (202639/1000000)⟩, ⟨178, true, (114127/1000000)⟩, ⟨578, true, (31689/250000)⟩, ⟨347, true, (51289/250000)⟩, ⟨47, true, (161147/1000000)⟩, ⟨369, true, (66883/500000)⟩, ⟨346, true, (6471/50000)⟩, ⟨18, true, (237271/1000000)⟩, ⟨479, true, (23349/250000)⟩, ⟨279, true, (72923/500000)⟩, ⟨129, true, (30721/250000)⟩, ⟨248, true, (13873/125000)⟩, ⟨48, true, (34437/250000)⟩, ⟨59, true, (132059/1000000)⟩, ⟨357, true, (74971/500000)⟩, ⟨148, true, (26747/200000)⟩, ⟨356, true, (21633/125000)⟩, ⟨269, true, (1119/8000)⟩, ⟨126, true, (116081/1000000)⟩, ⟨15, true, (1709/12500)⟩, ⟨16, true, (15097/100000)⟩, ⟨27, true, (180527/1000000)⟩, ⟨389, true, (393501/1000000)⟩, ⟨278, true, (90167/250000)⟩, ⟨247, true, (339167/1000000)⟩, ⟨245, true, (213863/500000)⟩, ⟨56, true, (43091/125000)⟩, ⟨289, true, (176497/250000)⟩, ⟨249, true, (176497/250000)⟩, ⟨35, true, (712283/1000000)⟩, ⟨78, true, (42029/200000)⟩, ⟨67, true, (19841/125000)⟩, ⟨37, true, (396791/1000000)⟩, ⟨457, true, (31991/250000)⟩, ⟨456, true, (120863/500000)⟩, ⟨179, true, (30503/250000)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 31, 33, 36, 37, 41, 45, 46, 47, 50, 51, 52, 55, 56, 61, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 41, [81, 23, 66], ⟨13, true, (33697/100000)⟩⟩, ⟨.polynomial 95, [34, 3, 58], ⟨89, true, (457157/1000000)⟩⟩, ⟨.polynomial 44, [79, 75, 21], ⟨235, true, (44883/125000)⟩⟩, ⟨.polynomial 45, [80, 24, 69], ⟨123, true, (302081/1000000)⟩⟩, ⟨.polynomial 46, [81, 24, 12], ⟨239, true, (366641/1000000)⟩⟩, ⟨.polynomial 49, [77, 17, 63], ⟨259, true, (165923/500000)⟩⟩, ⟨.polynomial 100, [12, 71, 17], ⟨349, true, (6118/15625)⟩⟩, ⟨.polynomial 87, [24, 72, 65], ⟨359, true, (167971/500000)⟩⟩]
def state48 : List Endpoint := [⟨359, true, (167971/500000)⟩, ⟨349, true, (6118/15625)⟩, ⟨259, true, (165923/500000)⟩, ⟨239, true, (366641/1000000)⟩, ⟨123, true, (302081/1000000)⟩, ⟨235, true, (44883/125000)⟩, ⟨89, true, (457157/1000000)⟩, ⟨13, true, (33697/100000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 96, [70, 19, 46], ⟨149, true, (38551/125000)⟩⟩, ⟨.polynomial 53, [13, 47, 66], ⟨189, true, (329139/1000000)⟩⟩, ⟨.polynomial 98, [39, 62], ⟨46, true, (112213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [67, 83, 91, 35, 43, 8], ⟨357, true, (29989/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [67, 31, 41, 93, 11, 34], ⟨16, true, (151731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [68, 32, 42, 94, 66, 5], ⟨369, false, (354449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [69, 2, 94, 49, 98, 15], ⟨27, true, (90703/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [69, 81, 2, 96, 70, 37], ⟨56, false, (579101/1000000)⟩⟩]
def state49 : List Endpoint := [⟨56, false, (579101/1000000)⟩, ⟨27, true, (90703/500000)⟩, ⟨369, false, (354449/1000000)⟩, ⟨16, true, (151731/1000000)⟩, ⟨357, true, (29989/200000)⟩, ⟨46, true, (112213/1000000)⟩, ⟨189, true, (329139/1000000)⟩, ⟨149, true, (38551/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [70, 82, 3, 97, 31, 84, 34], ⟨468, true, (105587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [71, 83, 4, 98, 19, 82, 55], ⟨679, true, (6641/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [70, 54, 98, 25, 97, 9, 78], ⟨179, true, (122033/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 78, 53, 99, 34, 83, 2], ⟨478, true, (102207/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [70, 86, 41, 97, 51, 13, 11], ⟨469, true, (19113/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [71, 87, 42, 98, 51, 46, 11], ⟨689, true, (99121/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [71, 59, 95, 96, 53, 16], ⟨269, true, (139881/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [71, 2, 0, 97, 99, 91, 48], ⟨368, true, (124941/1000000)⟩⟩]
def state50 : List Endpoint := [⟨368, true, (124941/1000000)⟩, ⟨269, true, (139881/1000000)⟩, ⟨689, true, (99121/250000)⟩, ⟨469, true, (19113/50000)⟩, ⟨478, true, (102207/1000000)⟩, ⟨179, true, (122033/1000000)⟩, ⟨679, true, (6641/62500)⟩, ⟨468, true, (105587/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 35, 36, 51, 100, 92, 49], ⟨378, true, (209489/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [72, 28, 95, 46, 52, 87, 5], ⟨467, true, (154071/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [72, 4, 3, 96, 54, 90, 89], ⟨456, true, (48937/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [73, 84, 39, 53, 55, 91, 90], ⟨457, true, (128579/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [72, 39, 93, 34, 24, 103, 41], ⟨127, true, (18773/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [70, 86, 94, 4, 24, 59], ⟨279, true, (145871/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [70, 91, 92, 2, 30, 62, 29], ⟨37, true, (198927/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [71, 92, 93, 3, 20, 60, 18], ⟨67, true, (160209/1000000)⟩⟩]
def state51 : List Endpoint := [⟨67, true, (160209/1000000)⟩, ⟨37, true, (198927/500000)⟩, ⟨279, true, (145871/1000000)⟩, ⟨127, true, (18773/100000)⟩, ⟨457, true, (128579/1000000)⟩, ⟨456, true, (48937/200000)⟩, ⟨467, true, (154071/1000000)⟩, ⟨378, true, (209489/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨67, true, (160209/1000000)⟩, ⟨37, true, (198927/500000)⟩, ⟨279, true, (145871/1000000)⟩, ⟨127, true, (18773/100000)⟩, ⟨457, true, (128579/1000000)⟩, ⟨456, true, (48937/200000)⟩, ⟨467, true, (154071/1000000)⟩, ⟨378, true, (209489/1000000)⟩, ⟨368, true, (124941/1000000)⟩, ⟨269, true, (139881/1000000)⟩, ⟨689, true, (99121/250000)⟩, ⟨478, true, (102207/1000000)⟩, ⟨179, true, (122033/1000000)⟩, ⟨679, true, (6641/62500)⟩, ⟨468, true, (105587/1000000)⟩, ⟨27, true, (90703/500000)⟩, ⟨369, false, (354449/1000000)⟩, ⟨16, true, (151731/1000000)⟩, ⟨357, true, (29989/200000)⟩, ⟨46, true, (112213/1000000)⟩, ⟨189, true, (329139/1000000)⟩, ⟨235, true, (44883/125000)⟩, ⟨89, true, (457157/1000000)⟩, ⟨79, true, (38503/250000)⟩, ⟨168, true, (202639/1000000)⟩, ⟨178, true, (114127/1000000)⟩, ⟨578, true, (31689/250000)⟩, ⟨347, true, (51289/250000)⟩, ⟨369, true, (66883/500000)⟩, ⟨346, true, (6471/50000)⟩, ⟨18, true, (237271/1000000)⟩, ⟨479, true, (23349/250000)⟩, ⟨129, true, (30721/250000)⟩, ⟨248, true, (13873/125000)⟩, ⟨48, true, (34437/250000)⟩, ⟨59, true, (132059/1000000)⟩, ⟨356, true, (21633/125000)⟩, ⟨15, true, (1709/12500)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 29, 30, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 48, 51, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [39, 60, 61, 4, 29, 36, 65], ⟨367, true, (112469/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [39, 13, 32, 62, 35, 31, 23], ⟨78, true, (42661/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [40, 14, 33, 63, 16, 26, 12], ⟨678, true, (4389/25000)⟩⟩, ⟨.polynomial 88, [23, 43], ⟨139, true, (103723/500000)⟩⟩, ⟨.polynomial 60, [3, 62], ⟨35, true, (712319/1000000)⟩⟩, ⟨.polynomial 61, [75, 18], ⟨249, true, (353053/500000)⟩⟩, ⟨.polynomial 62, [76, 19], ⟨289, true, (353053/500000)⟩⟩, ⟨.polynomial 63, [22, 86, 78], ⟨25, true, (183703/500000)⟩⟩]
def state52 : List Endpoint := [⟨25, true, (183703/500000)⟩, ⟨289, true, (353053/500000)⟩, ⟨249, true, (353053/500000)⟩, ⟨35, true, (712319/1000000)⟩, ⟨139, true, (103723/500000)⟩, ⟨678, true, (4389/25000)⟩, ⟨78, true, (42661/200000)⟩, ⟨367, true, (112469/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 64, [88, 25, 73], ⟨13, true, (337731/1000000)⟩⟩, ⟨.polynomial 65, [89, 86, 17], ⟨38, true, (310941/1000000)⟩⟩, ⟨.polynomial 66, [89, 10, 68], ⟨56, true, (346209/1000000)⟩⟩, ⟨.polynomial 89, [90, 9, 37], ⟨58, true, (433061/1000000)⟩⟩, ⟨.polynomial 90, [10, 35, 68], ⟨89, true, (460317/1000000)⟩⟩, ⟨.polynomial 67, [89, 22, 41], ⟨239, true, (366647/1000000)⟩⟩, ⟨.polynomial 0, [87, 86, 19], ⟨245, true, (86137/200000)⟩⟩, ⟨.polynomial 68, [88, 85, 21], ⟨247, true, (340071/1000000)⟩⟩]
def state53 : List Endpoint := [⟨247, true, (340071/1000000)⟩, ⟨245, true, (86137/200000)⟩, ⟨239, true, (366647/1000000)⟩, ⟨89, true, (460317/1000000)⟩, ⟨58, true, (433061/1000000)⟩, ⟨56, true, (346209/1000000)⟩, ⟨38, true, (310941/1000000)⟩, ⟨13, true, (337731/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 69, [87, 19, 76], ⟨125, true, (37373/100000)⟩⟩, ⟨.polynomial 70, [88, 19, 74], ⟨259, true, (331871/1000000)⟩⟩, ⟨.polynomial 71, [88, 87, 15], ⟨278, true, (9039/25000)⟩⟩, ⟨.polynomial 72, [37, 83, 76], ⟨359, true, (67189/200000)⟩⟩, ⟨.polynomial 73, [27, 84, 76], ⟨389, true, (395489/1000000)⟩⟩, ⟨.polynomial 74, [25, 82, 81], ⟨145, true, (314579/1000000)⟩⟩, ⟨.polynomial 75, [83, 53, 34], ⟨149, true, (308429/1000000)⟩⟩, ⟨.polynomial 77, [48, 35, 79], ⟨189, true, (8229/25000)⟩⟩]
def state54 : List Endpoint := [⟨189, true, (8229/25000)⟩, ⟨149, true, (308429/1000000)⟩, ⟨145, true, (314579/1000000)⟩, ⟨389, true, (395489/1000000)⟩, ⟨359, true, (67189/200000)⟩, ⟨278, true, (9039/25000)⟩, ⟨259, true, (331871/1000000)⟩, ⟨125, true, (37373/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 99, [107, 103, 16, 25, 78], ⟨27, true, (182277/1000000)⟩⟩, ⟨.polynomial 78, [16, 14, 105, 62, 79], ⟨16, true, (152629/1000000)⟩⟩, ⟨.polynomial 2, [21, 104, 17, 61, 78], ⟨15, true, (68657/500000)⟩⟩, ⟨.polynomial 3, [109, 20, 108, 59, 73], ⟨29, true, (119803/1000000)⟩⟩, ⟨.polynomial 5, [102, 100, 101, 11, 76], ⟨126, true, (116099/1000000)⟩⟩, ⟨.polynomial 6, [102, 11, 23, 101, 77], ⟨269, true, (139901/1000000)⟩⟩, ⟨.polynomial 9, [25, 95, 110, 96, 83], ⟨356, true, (173069/1000000)⟩⟩, ⟨.polynomial 11, [64, 93, 25, 94, 79], ⟨489, true, (110129/1000000)⟩⟩]
def state55 : List Endpoint := [⟨489, true, (110129/1000000)⟩, ⟨356, true, (173069/1000000)⟩, ⟨269, true, (139901/1000000)⟩, ⟨126, true, (116099/1000000)⟩, ⟨29, true, (119803/1000000)⟩, ⟨15, true, (68657/500000)⟩, ⟨16, true, (152629/1000000)⟩, ⟨27, true, (182277/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 12, [100, 95, 99, 10, 76], ⟨148, true, (133843/1000000)⟩⟩, ⟨.polynomial 14, [28, 104, 112, 54, 88], ⟨357, true, (2999/20000)⟩⟩, ⟨.polynomial 80, [29, 93, 7, 14, 76], ⟨59, true, (66151/500000)⟩⟩, ⟨.polynomial 16, [25, 98, 23, 102, 76], ⟨48, true, (17317/125000)⟩⟩, ⟨.polynomial 17, [111, 4, 29, 103, 76], ⟨248, true, (111003/1000000)⟩⟩, ⟨.polynomial 18, [9, 14, 115, 31, 87], ⟨129, true, (122933/1000000)⟩⟩, ⟨.polynomial 19, [24, 94, 31, 102, 78], ⟨279, true, (4559/31250)⟩⟩, ⟨.polynomial 91, [33, 95, 0, 7, 84], ⟨479, true, (46709/500000)⟩⟩]
def state56 : List Endpoint := [⟨479, true, (46709/500000)⟩, ⟨279, true, (4559/31250)⟩, ⟨129, true, (122933/1000000)⟩, ⟨248, true, (111003/1000000)⟩, ⟨48, true, (17317/125000)⟩, ⟨59, true, (66151/500000)⟩, ⟨357, true, (2999/20000)⟩, ⟨148, true, (133843/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨479, true, (46709/500000)⟩, ⟨279, true, (4559/31250)⟩, ⟨129, true, (122933/1000000)⟩, ⟨248, true, (111003/1000000)⟩, ⟨48, true, (17317/125000)⟩, ⟨59, true, (66151/500000)⟩, ⟨357, true, (2999/20000)⟩, ⟨148, true, (133843/1000000)⟩, ⟨489, true, (110129/1000000)⟩, ⟨356, true, (173069/1000000)⟩, ⟨269, true, (139901/1000000)⟩, ⟨126, true, (116099/1000000)⟩, ⟨15, true, (68657/500000)⟩, ⟨16, true, (152629/1000000)⟩, ⟨27, true, (182277/1000000)⟩, ⟨189, true, (8229/25000)⟩, ⟨389, true, (395489/1000000)⟩, ⟨278, true, (9039/25000)⟩, ⟨247, true, (340071/1000000)⟩, ⟨245, true, (86137/200000)⟩, ⟨239, true, (366647/1000000)⟩, ⟨89, true, (460317/1000000)⟩, ⟨56, true, (346209/1000000)⟩, ⟨13, true, (337731/1000000)⟩, ⟨289, true, (353053/500000)⟩, ⟨249, true, (353053/500000)⟩, ⟨35, true, (712319/1000000)⟩, ⟨139, true, (103723/500000)⟩, ⟨78, true, (42661/200000)⟩, ⟨67, true, (160209/1000000)⟩, ⟨37, true, (198927/500000)⟩, ⟨127, true, (18773/100000)⟩, ⟨457, true, (128579/1000000)⟩, ⟨456, true, (48937/200000)⟩, ⟨368, true, (124941/1000000)⟩, ⟨689, true, (99121/250000)⟩, ⟨478, true, (102207/1000000)⟩, ⟨179, true, (122033/1000000)⟩, ⟨369, false, (354449/1000000)⟩, ⟨46, true, (112213/1000000)⟩, ⟨347, true, (51289/250000)⟩, ⟨369, true, (66883/500000)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 21, 24, 25, 26, 27, 29, 31, 33, 34, 35, 36, 38, 40, 41, 43, 44, 45, 48, 50, 51, 52, 56, 59, 67, 68, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 92, [15, 84, 21, 69, 82, 34, 38], ⟨18, true, (59981/250000)⟩⟩, ⟨.polynomial 82, [4, 42, 9, 81, 26, 35, 50], ⟨346, true, (12951/100000)⟩⟩, ⟨.polynomial 28, [17, 82, 26, 71, 4, 36, 52], ⟨369, true, (133811/1000000)⟩⟩, ⟨.polynomial 33, [29, 68, 15, 43, 26, 35, 49], ⟨47, true, (40571/250000)⟩⟩, ⟨.polynomial 83, [83, 4, 20, 22, 24, 40, 53], ⟨347, true, (206481/1000000)⟩⟩, ⟨.polynomial 84, [8, 66, 13, 80, 29, 37, 56], ⟨578, true, (63637/500000)⟩⟩, ⟨.polynomial 85, [9, 43, 14, 37, 30, 71, 57], ⟨178, true, (114167/1000000)⟩⟩, ⟨.polynomial 93, [30, 42, 34, 88, 89, 41, 63], ⟨168, true, (51043/250000)⟩⟩]
def state57 : List Endpoint := [⟨168, true, (51043/250000)⟩, ⟨178, true, (114167/1000000)⟩, ⟨578, true, (63637/500000)⟩, ⟨347, true, (206481/1000000)⟩, ⟨47, true, (40571/250000)⟩, ⟨369, true, (133811/1000000)⟩, ⟨346, true, (12951/100000)⟩, ⟨18, true, (59981/250000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 86, [34, 45, 20, 76, 31, 69, 54], ⟨79, true, (77177/500000)⟩⟩, ⟨.polynomial 37, [23, 92, 84], ⟨25, true, (368277/1000000)⟩⟩, ⟨.polynomial 38, [94, 49, 8], ⟨34, true, (334723/1000000)⟩⟩, ⟨.polynomial 41, [95, 24, 80], ⟨13, true, (338629/1000000)⟩⟩, ⟨.polynomial 95, [40, 3, 72], ⟨89, true, (460659/1000000)⟩⟩, ⟨.polynomial 44, [93, 89, 22], ⟨235, true, (359069/1000000)⟩⟩, ⟨.polynomial 45, [94, 25, 83], ⟨123, true, (302099/1000000)⟩⟩, ⟨.polynomial 46, [95, 25, 12], ⟨239, true, (45839/125000)⟩⟩]
def state58 : List Endpoint := [⟨239, true, (45839/125000)⟩, ⟨123, true, (302099/1000000)⟩, ⟨235, true, (359069/1000000)⟩, ⟨89, true, (460659/1000000)⟩, ⟨13, true, (338629/1000000)⟩, ⟨34, true, (334723/1000000)⟩, ⟨25, true, (368277/1000000)⟩, ⟨79, true, (77177/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 49, [91, 17, 77], ⟨259, true, (20743/62500)⟩⟩, ⟨.polynomial 100, [12, 85, 17], ⟨349, true, (392899/1000000)⟩⟩, ⟨.polynomial 87, [24, 86, 79], ⟨359, true, (6719/20000)⟩⟩, ⟨.polynomial 96, [84, 19, 56], ⟨149, true, (308451/1000000)⟩⟩, ⟨.polynomial 53, [13, 57, 80], ⟨189, true, (823/2500)⟩⟩, ⟨.polynomial 98, [43, 76], ⟨46, true, (22539/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [81, 97, 105, 36, 48, 8], ⟨357, true, (149951/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [81, 32, 45, 107, 11, 35], ⟨16, true, (7653/50000)⟩⟩]
def state59 : List Endpoint := [⟨16, true, (7653/50000)⟩, ⟨357, true, (149951/1000000)⟩, ⟨46, true, (22539/200000)⟩, ⟨189, true, (823/2500)⟩, ⟨149, true, (308451/1000000)⟩, ⟨359, true, (6719/20000)⟩, ⟨349, true, (392899/1000000)⟩, ⟨259, true, (20743/62500)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [82, 33, 46, 108, 80, 5], ⟨369, false, (4413/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [83, 2, 108, 55, 112, 15], ⟨27, true, (36537/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [83, 95, 2, 110, 84, 38], ⟨56, false, (289507/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [84, 96, 3, 111, 31, 98, 34], ⟨468, true, (105719/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [85, 97, 4, 112, 19, 96, 65], ⟨679, true, (106309/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [84, 61, 112, 25, 111, 9, 92], ⟨179, true, (122039/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 92, 59, 113, 34, 97, 2], ⟨478, true, (25589/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [84, 100, 42, 111, 56, 13, 11], ⟨469, true, (95639/250000)⟩⟩]
def state60 : List Endpoint := [⟨469, true, (95639/250000)⟩, ⟨478, true, (25589/250000)⟩, ⟨179, true, (122039/1000000)⟩, ⟨679, true, (106309/1000000)⟩, ⟨468, true, (105719/1000000)⟩, ⟨56, false, (289507/500000)⟩, ⟨27, true, (36537/200000)⟩, ⟨369, false, (4413/12500)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [85, 101, 43, 112, 56, 48, 11], ⟨689, true, (39691/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [85, 66, 109, 110, 58, 16], ⟨269, true, (139903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [85, 2, 0, 111, 113, 105, 50], ⟨368, true, (3911/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [86, 35, 36, 53, 114, 106, 51], ⟨378, true, (210573/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [86, 28, 109, 47, 54, 101, 5], ⟨467, true, (30953/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [86, 4, 3, 110, 56, 104, 103], ⟨456, true, (24619/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [87, 98, 39, 55, 57, 105, 104], ⟨457, true, (64447/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [86, 39, 107, 34, 24, 117, 41], ⟨127, true, (7511/40000)⟩⟩]
def state61 : List Endpoint := [⟨127, true, (7511/40000)⟩, ⟨457, true, (64447/500000)⟩, ⟨456, true, (24619/100000)⟩, ⟨467, true, (30953/200000)⟩, ⟨378, true, (210573/1000000)⟩, ⟨368, true, (3911/31250)⟩, ⟨269, true, (139903/1000000)⟩, ⟨689, true, (39691/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨127, true, (7511/40000)⟩, ⟨457, true, (64447/500000)⟩, ⟨456, true, (24619/100000)⟩, ⟨467, true, (30953/200000)⟩, ⟨378, true, (210573/1000000)⟩, ⟨368, true, (3911/31250)⟩, ⟨269, true, (139903/1000000)⟩, ⟨689, true, (39691/100000)⟩, ⟨478, true, (25589/250000)⟩, ⟨179, true, (122039/1000000)⟩, ⟨679, true, (106309/1000000)⟩, ⟨468, true, (105719/1000000)⟩, ⟨27, true, (36537/200000)⟩, ⟨369, false, (4413/12500)⟩, ⟨16, true, (7653/50000)⟩, ⟨357, true, (149951/1000000)⟩, ⟨46, true, (22539/200000)⟩, ⟨189, true, (823/2500)⟩, ⟨239, true, (45839/125000)⟩, ⟨235, true, (359069/1000000)⟩, ⟨89, true, (460659/1000000)⟩, ⟨13, true, (338629/1000000)⟩, ⟨34, true, (334723/1000000)⟩, ⟨79, true, (77177/500000)⟩, ⟨168, true, (51043/250000)⟩, ⟨178, true, (114167/1000000)⟩, ⟨578, true, (63637/500000)⟩, ⟨347, true, (206481/1000000)⟩, ⟨369, true, (133811/1000000)⟩, ⟨346, true, (12951/100000)⟩, ⟨18, true, (59981/250000)⟩, ⟨479, true, (46709/500000)⟩, ⟨129, true, (122933/1000000)⟩, ⟨248, true, (111003/1000000)⟩, ⟨48, true, (17317/125000)⟩, ⟨59, true, (66151/500000)⟩, ⟨356, true, (173069/1000000)⟩, ⟨15, true, (68657/500000)⟩, ⟨56, true, (346209/1000000)⟩, ⟨289, true, (353053/500000)⟩, ⟨35, true, (712319/1000000)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 49, 52, 62, 64, 66, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [43, 59, 67, 4, 18, 39], ⟨279, true, (145897/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [43, 64, 65, 2, 23, 41, 22], ⟨37, true, (398741/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [44, 65, 66, 3, 18, 40, 16], ⟨67, true, (40269/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [45, 66, 67, 4, 32, 39, 71], ⟨367, true, (22497/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [45, 13, 35, 68, 38, 34, 24], ⟨78, true, (53731/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [46, 14, 36, 69, 16, 29, 12], ⟨678, true, (88001/500000)⟩⟩, ⟨.polynomial 88, [23, 49], ⟨139, true, (41497/200000)⟩⟩, ⟨.polynomial 60, [3, 68], ⟨35, true, (142467/200000)⟩⟩]
def state62 : List Endpoint := [⟨35, true, (142467/200000)⟩, ⟨139, true, (41497/200000)⟩, ⟨678, true, (88001/500000)⟩, ⟨78, true, (53731/250000)⟩, ⟨367, true, (22497/200000)⟩, ⟨67, true, (40269/250000)⟩, ⟨37, true, (398741/1000000)⟩, ⟨279, true, (145897/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 61, [81, 18], ⟨249, true, (706159/1000000)⟩⟩, ⟨.polynomial 62, [82, 19], ⟨289, true, (706159/1000000)⟩⟩, ⟨.polynomial 63, [22, 92, 84], ⟨25, true, (73737/200000)⟩⟩, ⟨.polynomial 64, [94, 25, 79], ⟨13, true, (16953/50000)⟩⟩, ⟨.polynomial 65, [95, 92, 17], ⟨38, true, (19447/62500)⟩⟩, ⟨.polynomial 66, [95, 10, 74], ⟨56, true, (86769/250000)⟩⟩, ⟨.polynomial 89, [96, 9, 40], ⟨58, true, (217599/500000)⟩⟩, ⟨.polynomial 90, [10, 38, 74], ⟨89, true, (231139/500000)⟩⟩]
def state63 : List Endpoint := [⟨89, true, (231139/500000)⟩, ⟨58, true, (217599/500000)⟩, ⟨56, true, (86769/250000)⟩, ⟨38, true, (19447/62500)⟩, ⟨13, true, (16953/50000)⟩, ⟨25, true, (73737/200000)⟩, ⟨289, true, (706159/1000000)⟩, ⟨249, true, (706159/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 67, [95, 22, 44], ⟨239, true, (183357/500000)⟩⟩, ⟨.polynomial 0, [93, 92, 19], ⟨245, true, (43219/100000)⟩⟩, ⟨.polynomial 68, [94, 91, 21], ⟨247, true, (68153/200000)⟩⟩, ⟨.polynomial 69, [93, 19, 82], ⟨125, true, (14951/40000)⟩⟩, ⟨.polynomial 70, [94, 19, 80], ⟨259, true, (331897/1000000)⟩⟩, ⟨.polynomial 71, [94, 93, 15], ⟨278, true, (181001/500000)⟩⟩, ⟨.polynomial 72, [37, 89, 82], ⟨359, true, (335951/1000000)⟩⟩, ⟨.polynomial 73, [27, 90, 82], ⟨389, true, (396573/1000000)⟩⟩]
def state64 : List Endpoint := [⟨389, true, (396573/1000000)⟩, ⟨359, true, (335951/1000000)⟩, ⟨278, true, (181001/500000)⟩, ⟨259, true, (331897/1000000)⟩, ⟨125, true, (14951/40000)⟩, ⟨247, true, (68153/200000)⟩, ⟨245, true, (43219/100000)⟩, ⟨239, true, (183357/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 74, [25, 88, 87], ⟨145, true, (157447/500000)⟩⟩, ⟨.polynomial 75, [89, 56, 34], ⟨149, true, (308457/1000000)⟩⟩, ⟨.polynomial 77, [51, 35, 85], ⟨189, true, (164603/500000)⟩⟩, ⟨.polynomial 99, [113, 109, 16, 25, 84], ⟨27, true, (183261/1000000)⟩⟩, ⟨.polynomial 78, [16, 14, 111, 65, 85], ⟨16, true, (76791/500000)⟩⟩, ⟨.polynomial 2, [21, 110, 17, 64, 84], ⟨15, true, (27527/200000)⟩⟩, ⟨.polynomial 3, [115, 20, 114, 62, 79], ⟨29, true, (59913/500000)⟩⟩, ⟨.polynomial 5, [108, 106, 107, 11, 82], ⟨126, true, (58053/500000)⟩⟩]
def state65 : List Endpoint := [⟨126, true, (58053/500000)⟩, ⟨29, true, (59913/500000)⟩, ⟨15, true, (27527/200000)⟩, ⟨16, true, (76791/500000)⟩, ⟨27, true, (183261/1000000)⟩, ⟨189, true, (164603/500000)⟩, ⟨149, true, (308457/1000000)⟩, ⟨145, true, (157447/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨126, true, (58053/500000)⟩, ⟨29, true, (59913/500000)⟩, ⟨15, true, (27527/200000)⟩, ⟨16, true, (76791/500000)⟩, ⟨27, true, (183261/1000000)⟩, ⟨189, true, (164603/500000)⟩, ⟨149, true, (308457/1000000)⟩, ⟨145, true, (157447/500000)⟩, ⟨389, true, (396573/1000000)⟩, ⟨359, true, (335951/1000000)⟩, ⟨278, true, (181001/500000)⟩, ⟨259, true, (331897/1000000)⟩, ⟨247, true, (68153/200000)⟩, ⟨245, true, (43219/100000)⟩, ⟨239, true, (183357/500000)⟩, ⟨89, true, (231139/500000)⟩, ⟨58, true, (217599/500000)⟩, ⟨56, true, (86769/250000)⟩, ⟨38, true, (19447/62500)⟩, ⟨13, true, (16953/50000)⟩, ⟨289, true, (706159/1000000)⟩, ⟨249, true, (706159/1000000)⟩, ⟨35, true, (142467/200000)⟩, ⟨139, true, (41497/200000)⟩, ⟨78, true, (53731/250000)⟩, ⟨67, true, (40269/250000)⟩, ⟨37, true, (398741/1000000)⟩, ⟨127, true, (7511/40000)⟩, ⟨457, true, (64447/500000)⟩, ⟨456, true, (24619/100000)⟩, ⟨368, true, (3911/31250)⟩, ⟨689, true, (39691/100000)⟩, ⟨478, true, (25589/250000)⟩, ⟨179, true, (122039/1000000)⟩, ⟨369, false, (4413/12500)⟩, ⟨46, true, (22539/200000)⟩, ⟨235, true, (359069/1000000)⟩, ⟨347, true, (206481/1000000)⟩, ⟨369, true, (133811/1000000)⟩, ⟨248, true, (111003/1000000)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 29, 30, 32, 33, 34, 37, 39, 40, 41, 45, 48, 51, 59, 60, 65, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 6, [75, 11, 21, 74, 50], ⟨269, true, (139911/1000000)⟩⟩, ⟨.polynomial 9, [23, 68, 83, 69, 56], ⟨356, true, (10817/62500)⟩⟩, ⟨.polynomial 11, [41, 66, 23, 67, 52], ⟨489, true, (110139/1000000)⟩⟩, ⟨.polynomial 12, [73, 68, 72, 10, 49], ⟨148, true, (133899/1000000)⟩⟩, ⟨.polynomial 14, [26, 77, 85, 40, 61], ⟨357, true, (149953/1000000)⟩⟩, ⟨.polynomial 80, [27, 66, 7, 14, 49], ⟨59, true, (8277/62500)⟩⟩, ⟨.polynomial 16, [24, 71, 22, 75, 49], ⟨48, true, (138973/1000000)⟩⟩, ⟨.polynomial 17, [84, 4, 27, 76, 49], ⟨248, true, (27753/250000)⟩⟩]
def state66 : List Endpoint := [⟨248, true, (27753/250000)⟩, ⟨48, true, (138973/1000000)⟩, ⟨59, true, (8277/62500)⟩, ⟨357, true, (149953/1000000)⟩, ⟨148, true, (133899/1000000)⟩, ⟨489, true, (110139/1000000)⟩, ⟨356, true, (10817/62500)⟩, ⟨269, true, (139911/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 18, [9, 14, 88, 29, 60], ⟨129, true, (122951/1000000)⟩⟩, ⟨.polynomial 19, [23, 67, 29, 75, 51], ⟨279, true, (29181/200000)⟩⟩, ⟨.polynomial 91, [31, 68, 0, 7, 57], ⟨479, true, (23357/250000)⟩⟩, ⟨.polynomial 92, [16, 93, 26, 78, 91, 41, 45], ⟨18, true, (48293/200000)⟩⟩, ⟨.polynomial 82, [4, 50, 9, 90, 33, 42, 59], ⟨346, true, (4053/31250)⟩⟩, ⟨.polynomial 28, [18, 91, 33, 80, 4, 43, 61], ⟨369, true, (4183/31250)⟩⟩, ⟨.polynomial 33, [36, 77, 16, 51, 33, 42, 58], ⟨47, true, (32581/200000)⟩⟩, ⟨.polynomial 83, [92, 4, 23, 27, 29, 47, 62], ⟨347, true, (25911/125000)⟩⟩]
def state67 : List Endpoint := [⟨347, true, (25911/125000)⟩, ⟨47, true, (32581/200000)⟩, ⟨369, true, (4183/31250)⟩, ⟨346, true, (4053/31250)⟩, ⟨18, true, (48293/200000)⟩, ⟨479, true, (23357/250000)⟩, ⟨279, true, (29181/200000)⟩, ⟨129, true, (122951/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 84, [8, 75, 13, 89, 36, 44, 65], ⟨578, true, (63769/500000)⟩⟩, ⟨.polynomial 85, [9, 50, 14, 44, 37, 80, 66], ⟨178, true, (114183/1000000)⟩⟩, ⟨.polynomial 93, [37, 49, 41, 97, 98, 48, 72], ⟨168, true, (205033/1000000)⟩⟩, ⟨.polynomial 86, [41, 52, 21, 85, 38, 78, 63], ⟨79, true, (77271/500000)⟩⟩, ⟨.polynomial 37, [24, 101, 93], ⟨25, true, (369261/1000000)⟩⟩, ⟨.polynomial 38, [103, 56, 8], ⟨34, true, (335391/1000000)⟩⟩, ⟨.polynomial 41, [104, 25, 89], ⟨13, true, (169791/500000)⟩⟩, ⟨.polynomial 95, [47, 3, 81], ⟨89, true, (231233/500000)⟩⟩]
def state68 : List Endpoint := [⟨89, true, (231233/500000)⟩, ⟨13, true, (169791/500000)⟩, ⟨34, true, (335391/1000000)⟩, ⟨25, true, (369261/1000000)⟩, ⟨79, true, (77271/500000)⟩, ⟨168, true, (205033/1000000)⟩, ⟨178, true, (114183/1000000)⟩, ⟨578, true, (63769/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 44, [102, 98, 22], ⟨235, true, (11221/31250)⟩⟩, ⟨.polynomial 45, [103, 25, 92], ⟨123, true, (151053/500000)⟩⟩, ⟨.polynomial 46, [104, 25, 12], ⟨239, true, (366767/1000000)⟩⟩, ⟨.polynomial 49, [100, 17, 86], ⟨259, true, (66381/200000)⟩⟩, ⟨.polynomial 100, [12, 94, 17], ⟨349, true, (98429/250000)⟩⟩, ⟨.polynomial 87, [24, 95, 88], ⟨359, true, (335953/1000000)⟩⟩, ⟨.polynomial 96, [93, 19, 63], ⟨149, true, (308467/1000000)⟩⟩, ⟨.polynomial 53, [13, 64, 89], ⟨189, true, (164611/500000)⟩⟩]
def state69 : List Endpoint := [⟨189, true, (164611/500000)⟩, ⟨149, true, (308467/1000000)⟩, ⟨359, true, (335953/1000000)⟩, ⟨349, true, (98429/250000)⟩, ⟨259, true, (66381/200000)⟩, ⟨239, true, (366767/1000000)⟩, ⟨123, true, (151053/500000)⟩, ⟨235, true, (11221/31250)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 98, [49, 85], ⟨46, true, (112977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [90, 106, 114, 37, 55, 8], ⟨357, true, (74977/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [90, 32, 51, 116, 11, 36], ⟨16, true, (15383/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [91, 33, 52, 117, 89, 5], ⟨369, false, (44027/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [92, 2, 117, 62, 121, 15], ⟨27, true, (183531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [92, 104, 2, 119, 93, 39], ⟨56, false, (578967/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [93, 105, 3, 120, 31, 107, 34], ⟨468, true, (1653/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [94, 106, 4, 121, 19, 105, 72], ⟨679, true, (53169/500000)⟩⟩]
def state70 : List Endpoint := [⟨679, true, (53169/500000)⟩, ⟨468, true, (1653/15625)⟩, ⟨56, false, (578967/1000000)⟩, ⟨27, true, (183531/1000000)⟩, ⟨369, false, (44027/125000)⟩, ⟨16, true, (15383/100000)⟩, ⟨357, true, (74977/500000)⟩, ⟨46, true, (112977/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨679, true, (53169/500000)⟩, ⟨468, true, (1653/15625)⟩, ⟨56, false, (578967/1000000)⟩, ⟨27, true, (183531/1000000)⟩, ⟨369, false, (44027/125000)⟩, ⟨16, true, (15383/100000)⟩, ⟨357, true, (74977/500000)⟩, ⟨46, true, (112977/1000000)⟩, ⟨189, true, (164611/500000)⟩, ⟨149, true, (308467/1000000)⟩, ⟨349, true, (98429/250000)⟩, ⟨259, true, (66381/200000)⟩, ⟨239, true, (366767/1000000)⟩, ⟨123, true, (151053/500000)⟩, ⟨89, true, (231233/500000)⟩, ⟨13, true, (169791/500000)⟩, ⟨34, true, (335391/1000000)⟩, ⟨79, true, (77271/500000)⟩, ⟨168, true, (205033/1000000)⟩, ⟨178, true, (114183/1000000)⟩, ⟨578, true, (63769/500000)⟩, ⟨347, true, (25911/125000)⟩, ⟨47, true, (32581/200000)⟩, ⟨369, true, (4183/31250)⟩, ⟨346, true, (4053/31250)⟩, ⟨18, true, (48293/200000)⟩, ⟨479, true, (23357/250000)⟩, ⟨279, true, (29181/200000)⟩, ⟨129, true, (122951/1000000)⟩, ⟨248, true, (27753/250000)⟩, ⟨48, true, (138973/1000000)⟩, ⟨59, true, (8277/62500)⟩, ⟨356, true, (10817/62500)⟩, ⟨126, true, (58053/500000)⟩, ⟨15, true, (27527/200000)⟩, ⟨389, true, (396573/1000000)⟩, ⟨278, true, (181001/500000)⟩, ⟨247, true, (68153/200000)⟩, ⟨245, true, (43219/100000)⟩, ⟨56, true, (86769/250000)⟩, ⟨289, true, (706159/1000000)⟩, ⟨249, true, (706159/1000000)⟩, ⟨35, true, (142467/200000)⟩, ⟨67, true, (40269/250000)⟩, ⟨457, true, (64447/500000)⟩, ⟨456, true, (24619/100000)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 38, 40, 42, 48, 50, 52, 53, 57, 60, 61, 62, 65, 68, 69, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [59, 44, 87, 22, 86, 9, 67], ⟨179, true, (122041/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 67, 44, 88, 31, 72, 2], ⟨478, true, (102439/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [59, 75, 35, 86, 43, 12, 11], ⟨469, true, (191363/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [60, 76, 36, 87, 43, 38, 11], ⟨689, true, (99283/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [60, 49, 84, 85, 45, 15], ⟨269, true, (17489/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [60, 2, 0, 86, 88, 80, 40], ⟨368, true, (31317/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [61, 32, 33, 43, 89, 81, 41], ⟨378, true, (42247/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [61, 25, 84, 40, 44, 76, 5], ⟨467, true, (77601/500000)⟩⟩]
def state71 : List Endpoint := [⟨467, true, (77601/500000)⟩, ⟨378, true, (42247/200000)⟩, ⟨368, true, (31317/250000)⟩, ⟨269, true, (17489/125000)⟩, ⟨689, true, (99283/250000)⟩, ⟨469, true, (191363/500000)⟩, ⟨478, true, (102439/1000000)⟩, ⟨179, true, (122041/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [61, 4, 3, 85, 46, 79, 78], ⟨456, true, (246959/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [62, 73, 36, 45, 47, 80, 79], ⟨457, true, (64527/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [61, 36, 82, 31, 23, 92, 38], ⟨127, true, (187791/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [59, 75, 83, 4, 23, 51], ⟨279, true, (18239/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 80, 81, 2, 28, 54, 27], ⟨37, true, (399367/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [60, 81, 82, 3, 20, 52, 18], ⟨67, true, (161581/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [61, 82, 83, 4, 38, 46, 87], ⟨367, true, (112517/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [61, 14, 41, 84, 45, 40, 29], ⟨78, true, (215809/1000000)⟩⟩]
def state72 : List Endpoint := [⟨78, true, (215809/1000000)⟩, ⟨367, true, (112517/1000000)⟩, ⟨67, true, (161581/1000000)⟩, ⟨37, true, (399367/1000000)⟩, ⟨279, true, (18239/125000)⟩, ⟨127, true, (187791/1000000)⟩, ⟨457, true, (64527/500000)⟩, ⟨456, true, (246959/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [62, 15, 42, 85, 17, 34, 12], ⟨678, true, (176247/1000000)⟩⟩, ⟨.polynomial 88, [25, 65], ⟨139, true, (207499/1000000)⟩⟩, ⟨.polynomial 60, [3, 84], ⟨35, true, (712367/1000000)⟩⟩, ⟨.polynomial 61, [97, 19], ⟨249, true, (176547/250000)⟩⟩, ⟨.polynomial 62, [98, 20], ⟨289, true, (176547/250000)⟩⟩, ⟨.polynomial 63, [24, 108, 100], ⟨25, true, (369531/1000000)⟩⟩, ⟨.polynomial 64, [110, 27, 95], ⟨13, true, (33983/100000)⟩⟩, ⟨.polynomial 65, [111, 108, 17], ⟨38, true, (77817/250000)⟩⟩]
def state73 : List Endpoint := [⟨38, true, (77817/250000)⟩, ⟨13, true, (33983/100000)⟩, ⟨25, true, (369531/1000000)⟩, ⟨289, true, (176547/250000)⟩, ⟨249, true, (176547/250000)⟩, ⟨35, true, (712367/1000000)⟩, ⟨139, true, (207499/1000000)⟩, ⟨678, true, (176247/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨38, true, (77817/250000)⟩, ⟨13, true, (33983/100000)⟩, ⟨25, true, (369531/1000000)⟩, ⟨289, true, (176547/250000)⟩, ⟨249, true, (176547/250000)⟩, ⟨35, true, (712367/1000000)⟩, ⟨139, true, (207499/1000000)⟩, ⟨678, true, (176247/1000000)⟩, ⟨78, true, (215809/1000000)⟩, ⟨67, true, (161581/1000000)⟩, ⟨37, true, (399367/1000000)⟩, ⟨279, true, (18239/125000)⟩, ⟨127, true, (187791/1000000)⟩, ⟨457, true, (64527/500000)⟩, ⟨456, true, (246959/1000000)⟩, ⟨467, true, (77601/500000)⟩, ⟨378, true, (42247/200000)⟩, ⟨368, true, (31317/250000)⟩, ⟨269, true, (17489/125000)⟩, ⟨689, true, (99283/250000)⟩, ⟨478, true, (102439/1000000)⟩, ⟨179, true, (122041/1000000)⟩, ⟨369, false, (44027/125000)⟩, ⟨357, true, (74977/500000)⟩, ⟨46, true, (112977/1000000)⟩, ⟨79, true, (77271/500000)⟩, ⟨178, true, (114183/1000000)⟩, ⟨578, true, (63769/500000)⟩, ⟨347, true, (25911/125000)⟩, ⟨369, true, (4183/31250)⟩, ⟨479, true, (23357/250000)⟩, ⟨129, true, (122951/1000000)⟩, ⟨248, true, (27753/250000)⟩, ⟨59, true, (8277/62500)⟩, ⟨15, true, (27527/200000)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 28, 30, 31, 41, 43, 44, 45, 47, 50, 52, 53, 55, 58, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 66, [76, 9, 55], ⟨56, true, (347581/1000000)⟩⟩, ⟨.polynomial 89, [77, 9, 28], ⟨58, true, (436347/1000000)⟩⟩, ⟨.polynomial 90, [10, 27, 55], ⟨89, true, (463351/1000000)⟩⟩, ⟨.polynomial 67, [76, 21, 32], ⟨239, true, (22923/62500)⟩⟩, ⟨.polynomial 0, [74, 73, 18], ⟨245, true, (432959/1000000)⟩⟩, ⟨.polynomial 68, [75, 72, 20], ⟨247, true, (170601/500000)⟩⟩, ⟨.polynomial 69, [74, 18, 63], ⟨125, true, (373791/1000000)⟩⟩, ⟨.polynomial 70, [75, 18, 61], ⟨259, true, (41489/125000)⟩⟩]
def state74 : List Endpoint := [⟨259, true, (41489/125000)⟩, ⟨125, true, (373791/1000000)⟩, ⟨247, true, (170601/500000)⟩, ⟨245, true, (432959/1000000)⟩, ⟨239, true, (22923/62500)⟩, ⟨89, true, (463351/1000000)⟩, ⟨58, true, (436347/1000000)⟩, ⟨56, true, (347581/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 71, [75, 74, 15], ⟨278, true, (362247/1000000)⟩⟩, ⟨.polynomial 72, [32, 70, 63], ⟨359, true, (167977/500000)⟩⟩, ⟨.polynomial 73, [26, 71, 63], ⟨389, true, (79447/200000)⟩⟩, ⟨.polynomial 74, [24, 69, 68], ⟨145, true, (157527/500000)⟩⟩, ⟨.polynomial 75, [70, 42, 33], ⟨149, true, (308469/1000000)⟩⟩, ⟨.polynomial 77, [39, 34, 66], ⟨189, true, (41153/125000)⟩⟩, ⟨.polynomial 99, [94, 90, 16, 24, 65], ⟨27, true, (18393/100000)⟩⟩, ⟨.polynomial 78, [16, 14, 92, 49, 66], ⟨16, true, (154133/1000000)⟩⟩]
def state75 : List Endpoint := [⟨16, true, (154133/1000000)⟩, ⟨27, true, (18393/100000)⟩, ⟨189, true, (41153/125000)⟩, ⟨149, true, (308469/1000000)⟩, ⟨145, true, (157527/500000)⟩, ⟨389, true, (79447/200000)⟩, ⟨359, true, (167977/500000)⟩, ⟨278, true, (362247/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 2, [21, 91, 17, 49, 65], ⟨15, true, (6891/50000)⟩⟩, ⟨.polynomial 3, [96, 20, 95, 48, 60], ⟨29, true, (23967/200000)⟩⟩, ⟨.polynomial 5, [89, 87, 88, 11, 63], ⟨126, true, (29027/250000)⟩⟩, ⟨.polynomial 6, [89, 11, 23, 88, 64], ⟨269, true, (139917/1000000)⟩⟩, ⟨.polynomial 9, [25, 82, 97, 83, 70], ⟨356, true, (43269/250000)⟩⟩, ⟨.polynomial 11, [53, 80, 25, 81, 66], ⟨489, true, (1721/15625)⟩⟩, ⟨.polynomial 12, [87, 82, 86, 10, 63], ⟨148, true, (133927/1000000)⟩⟩, ⟨.polynomial 80, [28, 79, 6, 13, 62], ⟨59, true, (132509/1000000)⟩⟩]
def state76 : List Endpoint := [⟨59, true, (132509/1000000)⟩, ⟨148, true, (133927/1000000)⟩, ⟨489, true, (1721/15625)⟩, ⟨356, true, (43269/250000)⟩, ⟨269, true, (139917/1000000)⟩, ⟨126, true, (29027/250000)⟩, ⟨29, true, (23967/200000)⟩, ⟨15, true, (6891/50000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 16, [24, 84, 22, 88, 62], ⟨48, true, (139209/1000000)⟩⟩, ⟨.polynomial 17, [97, 3, 28, 89, 62], ⟨248, true, (13877/125000)⟩⟩, ⟨.polynomial 18, [8, 13, 101, 30, 73], ⟨129, true, (122959/1000000)⟩⟩, ⟨.polynomial 19, [23, 80, 30, 88, 64], ⟨279, true, (36479/250000)⟩⟩, ⟨.polynomial 91, [32, 81, 0, 6, 70], ⟨479, true, (93433/1000000)⟩⟩, ⟨.polynomial 92, [15, 106, 26, 91, 104, 46, 51], ⟨18, true, (242349/1000000)⟩⟩, ⟨.polynomial 82, [4, 59, 8, 103, 34, 47, 72], ⟨346, true, (129801/1000000)⟩⟩, ⟨.polynomial 28, [17, 104, 34, 93, 4, 48, 74], ⟨369, true, (133879/1000000)⟩⟩]
def state77 : List Endpoint := [⟨369, true, (133879/1000000)⟩, ⟨346, true, (129801/1000000)⟩, ⟨18, true, (242349/1000000)⟩, ⟨479, true, (93433/1000000)⟩, ⟨279, true, (36479/250000)⟩, ⟨129, true, (122959/1000000)⟩, ⟨248, true, (13877/125000)⟩, ⟨48, true, (139209/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 33, [37, 90, 15, 60, 33, 45, 71], ⟨47, true, (32653/200000)⟩⟩, ⟨.polynomial 83, [105, 4, 22, 27, 29, 53, 75], ⟨347, true, (103893/500000)⟩⟩, ⟨.polynomial 84, [8, 88, 12, 102, 37, 47, 78], ⟨578, true, (15959/125000)⟩⟩, ⟨.polynomial 85, [9, 56, 13, 47, 38, 93, 79], ⟨178, true, (11419/100000)⟩⟩, ⟨.polynomial 93, [37, 55, 42, 110, 111, 53, 85], ⟨168, true, (2569/12500)⟩⟩, ⟨.polynomial 86, [42, 58, 20, 98, 38, 91, 76], ⟨79, true, (38663/250000)⟩⟩, ⟨.polynomial 37, [23, 114, 106], ⟨25, true, (36993/100000)⟩⟩, ⟨.polynomial 38, [116, 63, 8], ⟨34, true, (167889/500000)⟩⟩]
def state78 : List Endpoint := [⟨34, true, (167889/500000)⟩, ⟨25, true, (36993/100000)⟩, ⟨79, true, (38663/250000)⟩, ⟨168, true, (2569/12500)⟩, ⟨178, true, (11419/100000)⟩, ⟨578, true, (15959/125000)⟩, ⟨347, true, (103893/500000)⟩, ⟨47, true, (32653/200000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨34, true, (167889/500000)⟩, ⟨25, true, (36993/100000)⟩, ⟨79, true, (38663/250000)⟩, ⟨168, true, (2569/12500)⟩, ⟨178, true, (11419/100000)⟩, ⟨578, true, (15959/125000)⟩, ⟨347, true, (103893/500000)⟩, ⟨47, true, (32653/200000)⟩, ⟨369, true, (133879/1000000)⟩, ⟨346, true, (129801/1000000)⟩, ⟨18, true, (242349/1000000)⟩, ⟨479, true, (93433/1000000)⟩, ⟨279, true, (36479/250000)⟩, ⟨129, true, (122959/1000000)⟩, ⟨248, true, (13877/125000)⟩, ⟨48, true, (139209/1000000)⟩, ⟨59, true, (132509/1000000)⟩, ⟨148, true, (133927/1000000)⟩, ⟨356, true, (43269/250000)⟩, ⟨269, true, (139917/1000000)⟩, ⟨126, true, (29027/250000)⟩, ⟨15, true, (6891/50000)⟩, ⟨16, true, (154133/1000000)⟩, ⟨27, true, (18393/100000)⟩, ⟨389, true, (79447/200000)⟩, ⟨278, true, (362247/1000000)⟩, ⟨247, true, (170601/500000)⟩, ⟨245, true, (432959/1000000)⟩, ⟨56, true, (347581/1000000)⟩, ⟨289, true, (176547/250000)⟩, ⟨249, true, (176547/250000)⟩, ⟨35, true, (712367/1000000)⟩, ⟨78, true, (215809/1000000)⟩, ⟨67, true, (161581/1000000)⟩, ⟨37, true, (399367/1000000)⟩, ⟨457, true, (64527/500000)⟩, ⟨456, true, (246959/1000000)⟩, ⟨179, true, (122041/1000000)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨349, false, (390615216751/500000000000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 29, 31, 34, 35, 39, 43, 44, 45, 48, 49, 50, 53, 54, 61, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 41, [80, 22, 65], ⟨13, true, (340133/1000000)⟩⟩, ⟨.polynomial 95, [33, 3, 57], ⟨89, true, (463461/1000000)⟩⟩, ⟨.polynomial 44, [78, 74, 20], ⟨235, true, (89769/250000)⟩⟩, ⟨.polynomial 45, [79, 23, 68], ⟨123, true, (75527/250000)⟩⟩, ⟨.polynomial 46, [80, 23, 12], ⟨239, true, (91699/250000)⟩⟩, ⟨.polynomial 49, [76, 17, 62], ⟨259, true, (82979/250000)⟩⟩, ⟨.polynomial 100, [12, 70, 17], ⟨349, true, (394219/1000000)⟩⟩, ⟨.polynomial 96, [68, 18, 44], ⟨149, true, (154237/500000)⟩⟩]
def state79 : List Endpoint := [⟨149, true, (154237/500000)⟩, ⟨349, true, (394219/1000000)⟩, ⟨259, true, (82979/250000)⟩, ⟨239, true, (91699/250000)⟩, ⟨123, true, (75527/250000)⟩, ⟨235, true, (89769/250000)⟩, ⟨89, true, (463461/1000000)⟩, ⟨13, true, (340133/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 53, [12, 45, 64], ⟨189, true, (329231/1000000)⟩⟩, ⟨.polynomial 98, [37, 60], ⟨46, true, (56571/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [65, 81, 89, 33, 41, 7], ⟨357, true, (149959/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [65, 29, 39, 91, 10, 32], ⟨16, true, (77139/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [66, 1, 91, 46, 95, 13], ⟨27, true, (92059/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [66, 78, 1, 93, 67, 34], ⟨56, false, (578939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [67, 79, 2, 94, 29, 81, 31], ⟨468, true, (105831/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [68, 80, 3, 95, 17, 79, 52], ⟨679, true, (53177/500000)⟩⟩]
def state80 : List Endpoint := [⟨679, true, (53177/500000)⟩, ⟨468, true, (105831/1000000)⟩, ⟨56, false, (578939/1000000)⟩, ⟨27, true, (92059/500000)⟩, ⟨16, true, (77139/500000)⟩, ⟨357, true, (149959/1000000)⟩, ⟨46, true, (56571/500000)⟩, ⟨189, true, (329231/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [67, 51, 95, 23, 94, 8, 75], ⟨179, true, (61021/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 75, 50, 96, 32, 80, 2], ⟨478, true, (25621/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [67, 83, 38, 94, 48, 11, 10], ⟨469, true, (95707/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [68, 84, 39, 95, 48, 43, 10], ⟨689, true, (79453/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [68, 56, 92, 93, 50, 14], ⟨269, true, (69959/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [68, 2, 0, 94, 96, 88, 45], ⟨368, true, (62669/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [69, 33, 34, 48, 97, 89, 46], ⟨378, true, (52911/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [69, 26, 92, 43, 49, 84, 5], ⟨467, true, (155461/1000000)⟩⟩]
def state81 : List Endpoint := [⟨467, true, (155461/1000000)⟩, ⟨378, true, (52911/250000)⟩, ⟨368, true, (62669/500000)⟩, ⟨269, true, (69959/500000)⟩, ⟨689, true, (79453/200000)⟩, ⟨469, true, (95707/250000)⟩, ⟨478, true, (25621/250000)⟩, ⟨179, true, (61021/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [69, 4, 3, 93, 51, 87, 86], ⟨456, true, (773/3125)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [70, 81, 37, 50, 52, 88, 87], ⟨457, true, (25827/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [69, 37, 90, 32, 22, 100, 39], ⟨127, true, (187799/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [67, 83, 91, 4, 22, 56], ⟨279, true, (456/3125)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [67, 88, 89, 2, 28, 59, 27], ⟨37, true, (399733/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [68, 89, 90, 3, 19, 57, 17], ⟨67, true, (80937/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [69, 90, 91, 4, 39, 48, 95], ⟨367, true, (22507/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [69, 14, 42, 92, 46, 41, 29], ⟨78, true, (2163/10000)⟩⟩]
def state82 : List Endpoint := [⟨78, true, (2163/10000)⟩, ⟨367, true, (22507/200000)⟩, ⟨67, true, (80937/500000)⟩, ⟨37, true, (399733/1000000)⟩, ⟨279, true, (456/3125)⟩, ⟨127, true, (187799/1000000)⟩, ⟨457, true, (25827/200000)⟩, ⟨456, true, (773/3125)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨78, true, (2163/10000)⟩, ⟨367, true, (22507/200000)⟩, ⟨67, true, (80937/500000)⟩, ⟨37, true, (399733/1000000)⟩, ⟨279, true, (456/3125)⟩, ⟨127, true, (187799/1000000)⟩, ⟨457, true, (25827/200000)⟩, ⟨456, true, (773/3125)⟩, ⟨467, true, (155461/1000000)⟩, ⟨378, true, (52911/250000)⟩, ⟨368, true, (62669/500000)⟩, ⟨269, true, (69959/500000)⟩, ⟨689, true, (79453/200000)⟩, ⟨478, true, (25621/250000)⟩, ⟨179, true, (61021/500000)⟩, ⟨679, true, (53177/500000)⟩, ⟨468, true, (105831/1000000)⟩, ⟨27, true, (92059/500000)⟩, ⟨16, true, (77139/500000)⟩, ⟨46, true, (56571/500000)⟩, ⟨189, true, (329231/1000000)⟩, ⟨168, true, (2569/12500)⟩, ⟨178, true, (11419/100000)⟩, ⟨578, true, (15959/125000)⟩, ⟨369, true, (133879/1000000)⟩, ⟨479, true, (93433/1000000)⟩, ⟨129, true, (122959/1000000)⟩, ⟨248, true, (13877/125000)⟩, ⟨59, true, (132509/1000000)⟩, ⟨15, true, (6891/50000)⟩, ⟨149, false, (258082618297/500000000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨358, false, (12486282527/25000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨345, false, (13170295553/25000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221799516627/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (487656854459/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 22, 23, 35, 36, 37, 40, 43, 45, 46, 48, 53, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [30, 14, 25, 52, 16, 21, 12], ⟨678, true, (35277/200000)⟩⟩, ⟨.polynomial 88, [21, 33], ⟨139, true, (12969/62500)⟩⟩, ⟨.polynomial 60, [3, 51], ⟨35, true, (142477/200000)⟩⟩, ⟨.polynomial 61, [64, 18], ⟨249, true, (176551/250000)⟩⟩, ⟨.polynomial 62, [65, 19], ⟨289, true, (176551/250000)⟩⟩, ⟨.polynomial 63, [22, 75, 67], ⟨25, true, (185059/500000)⟩⟩, ⟨.polynomial 64, [77, 24, 62], ⟨13, true, (170139/500000)⟩⟩, ⟨.polynomial 65, [78, 75, 17], ⟨38, true, (155669/500000)⟩⟩]
def state83 : List Endpoint := [⟨38, true, (155669/500000)⟩, ⟨13, true, (170139/500000)⟩, ⟨25, true, (185059/500000)⟩, ⟨289, true, (176551/250000)⟩, ⟨249, true, (176551/250000)⟩, ⟨35, true, (142477/200000)⟩, ⟨139, true, (12969/62500)⟩, ⟨678, true, (35277/200000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 66, [78, 10, 57], ⟨56, true, (173937/500000)⟩⟩, ⟨.polynomial 89, [79, 9, 32], ⟨58, true, (109243/250000)⟩⟩, ⟨.polynomial 67, [77, 21, 34], ⟨239, true, (366797/1000000)⟩⟩, ⟨.polynomial 0, [75, 74, 18], ⟨245, true, (5417/12500)⟩⟩, ⟨.polynomial 68, [76, 73, 20], ⟨247, true, (341461/1000000)⟩⟩, ⟨.polynomial 69, [75, 18, 64], ⟨125, true, (373799/1000000)⟩⟩, ⟨.polynomial 70, [76, 18, 62], ⟨259, true, (4149/12500)⟩⟩, ⟨.polynomial 71, [76, 75, 14], ⟨278, true, (72477/200000)⟩⟩]
def state84 : List Endpoint := [⟨278, true, (72477/200000)⟩, ⟨259, true, (4149/12500)⟩, ⟨125, true, (373799/1000000)⟩, ⟨247, true, (341461/1000000)⟩, ⟨245, true, (5417/12500)⟩, ⟨239, true, (366797/1000000)⟩, ⟨58, true, (109243/250000)⟩, ⟨56, true, (173937/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 73, [25, 71, 63], ⟨389, true, (99411/250000)⟩⟩, ⟨.polynomial 74, [23, 69, 68], ⟨145, true, (63027/200000)⟩⟩, ⟨.polynomial 75, [70, 43, 32], ⟨149, true, (12339/40000)⟩⟩, ⟨.polynomial 77, [41, 33, 66], ⟨189, true, (20577/62500)⟩⟩, ⟨.polynomial 99, [94, 90, 14, 23, 65], ⟨27, true, (92183/500000)⟩⟩, ⟨.polynomial 78, [14, 12, 92, 50, 66], ⟨16, true, (77227/500000)⟩⟩, ⟨.polynomial 2, [19, 91, 15, 50, 65], ⟨15, true, (17241/125000)⟩⟩, ⟨.polynomial 3, [96, 18, 95, 49, 60], ⟨29, true, (119839/1000000)⟩⟩]
def state85 : List Endpoint := [⟨29, true, (119839/1000000)⟩, ⟨15, true, (17241/125000)⟩, ⟨16, true, (77227/500000)⟩, ⟨27, true, (92183/500000)⟩, ⟨189, true, (20577/62500)⟩, ⟨149, true, (12339/40000)⟩, ⟨145, true, (63027/200000)⟩, ⟨389, true, (99411/250000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 5, [89, 87, 88, 10, 63], ⟨126, true, (116109/1000000)⟩⟩, ⟨.polynomial 6, [89, 10, 21, 88, 64], ⟨269, true, (139921/1000000)⟩⟩, ⟨.polynomial 9, [23, 82, 97, 83, 70], ⟨356, true, (173079/1000000)⟩⟩, ⟨.polynomial 11, [54, 80, 23, 81, 66], ⟨489, true, (110147/1000000)⟩⟩, ⟨.polynomial 12, [87, 82, 86, 10, 63], ⟨148, true, (66971/500000)⟩⟩, ⟨.polynomial 16, [21, 83, 19, 87, 62], ⟨48, true, (69669/500000)⟩⟩, ⟨.polynomial 17, [96, 2, 25, 88, 62], ⟨248, true, (111019/1000000)⟩⟩, ⟨.polynomial 18, [7, 12, 100, 27, 72], ⟨129, true, (122963/1000000)⟩⟩]
def state86 : List Endpoint := [⟨129, true, (122963/1000000)⟩, ⟨248, true, (111019/1000000)⟩, ⟨48, true, (69669/500000)⟩, ⟨148, true, (66971/500000)⟩, ⟨489, true, (110147/1000000)⟩, ⟨356, true, (173079/1000000)⟩, ⟨269, true, (139921/1000000)⟩, ⟨126, true, (116109/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨129, true, (122963/1000000)⟩, ⟨248, true, (111019/1000000)⟩, ⟨48, true, (69669/500000)⟩, ⟨148, true, (66971/500000)⟩, ⟨489, true, (110147/1000000)⟩, ⟨356, true, (173079/1000000)⟩, ⟨269, true, (139921/1000000)⟩, ⟨126, true, (116109/1000000)⟩, ⟨15, true, (17241/125000)⟩, ⟨16, true, (77227/500000)⟩, ⟨27, true, (92183/500000)⟩, ⟨189, true, (20577/62500)⟩, ⟨389, true, (99411/250000)⟩, ⟨278, true, (72477/200000)⟩, ⟨247, true, (341461/1000000)⟩, ⟨245, true, (5417/12500)⟩, ⟨239, true, (366797/1000000)⟩, ⟨56, true, (173937/500000)⟩, ⟨13, true, (170139/500000)⟩, ⟨289, true, (176551/250000)⟩, ⟨249, true, (176551/250000)⟩, ⟨35, true, (142477/200000)⟩, ⟨139, true, (12969/62500)⟩, ⟨67, true, (80937/500000)⟩, ⟨37, true, (399733/1000000)⟩, ⟨127, true, (187799/1000000)⟩, ⟨368, true, (62669/500000)⟩, ⟨689, true, (79453/200000)⟩, ⟨478, true, (25621/250000)⟩, ⟨179, true, (61021/500000)⟩, ⟨46, true, (56571/500000)⟩, ⟨369, true, (133879/1000000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨135, false, (424691/500000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157835585973/250000000000)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (100905263807/125000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 16, 19, 20, 21, 23, 25, 27, 28, 29, 30, 34, 35, 37, 42, 44, 45, 46, 51, 56, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 19, [16, 46, 19, 54, 33], ⟨279, true, (72961/500000)⟩⟩, ⟨.polynomial 91, [21, 47, 0, 5, 36], ⟨479, true, (23359/250000)⟩⟩, ⟨.polynomial 82, [3, 33, 6, 66, 22, 28, 37], ⟨346, true, (129863/1000000)⟩⟩, ⟨.polynomial 28, [14, 67, 22, 58, 3, 29, 39], ⟨369, true, (133893/1000000)⟩⟩, ⟨.polynomial 83, [67, 2, 16, 18, 20, 32, 39], ⟨347, true, (104043/500000)⟩⟩, ⟨.polynomial 85, [6, 34, 9, 30, 24, 56, 42], ⟨178, true, (57097/500000)⟩⟩, ⟨.polynomial 93, [24, 33, 28, 71, 72, 32, 48], ⟨168, true, (41161/200000)⟩⟩, ⟨.polynomial 86, [28, 36, 15, 61, 25, 54, 41], ⟨79, true, (154717/1000000)⟩⟩]
def state87 : List Endpoint := [⟨79, true, (154717/1000000)⟩, ⟨168, true, (41161/200000)⟩, ⟨178, true, (57097/500000)⟩, ⟨347, true, (104043/500000)⟩, ⟨369, true, (133893/1000000)⟩, ⟨346, true, (129863/1000000)⟩, ⟨479, true, (23359/250000)⟩, ⟨279, true, (72961/500000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 37, [18, 75, 68], ⟨25, true, (185183/500000)⟩⟩, ⟨.polynomial 38, [77, 39, 6], ⟨34, true, (67201/200000)⟩⟩, ⟨.polynomial 41, [78, 19, 65], ⟨13, true, (170227/500000)⟩⟩, ⟨.polynomial 44, [75, 72, 16], ⟨235, true, (359079/1000000)⟩⟩, ⟨.polynomial 46, [76, 18, 8], ⟨239, true, (183407/500000)⟩⟩, ⟨.polynomial 100, [8, 67, 11], ⟨349, true, (197261/500000)⟩⟩, ⟨.polynomial 96, [65, 12, 43], ⟨149, true, (154239/500000)⟩⟩, ⟨.polynomial 53, [9, 44, 61], ⟨189, true, (82309/250000)⟩⟩]
def state88 : List Endpoint := [⟨189, true, (82309/250000)⟩, ⟨149, true, (154239/500000)⟩, ⟨349, true, (197261/500000)⟩, ⟨239, true, (183407/500000)⟩, ⟨235, true, (359079/1000000)⟩, ⟨13, true, (170227/500000)⟩, ⟨34, true, (67201/200000)⟩, ⟨25, true, (185183/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 98, [33, 57], ⟨46, true, (113237/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [62, 77, 84, 27, 38, 5], ⟨357, true, (74981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [62, 23, 35, 86, 7, 26], ⟨16, true, (77269/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [63, 1, 86, 43, 90, 10], ⟨27, true, (92241/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [63, 75, 1, 88, 64, 28], ⟨56, false, (144731/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [64, 76, 2, 89, 23, 78, 24], ⟨468, true, (26463/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [65, 77, 3, 90, 14, 76, 51], ⟨679, true, (26591/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [2, 71, 46, 90, 25, 76, 1], ⟨478, true, (25627/250000)⟩⟩]
def state89 : List Endpoint := [⟨478, true, (25627/250000)⟩, ⟨679, true, (26591/250000)⟩, ⟨468, true, (26463/250000)⟩, ⟨56, false, (144731/250000)⟩, ⟨27, true, (92241/500000)⟩, ⟨16, true, (77269/500000)⟩, ⟨357, true, (74981/500000)⟩, ⟨46, true, (113237/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [63, 79, 31, 88, 44, 10, 9], ⟨469, true, (382889/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [64, 80, 32, 89, 44, 37, 9], ⟨689, true, (198673/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [63, 1, 32, 88, 89, 83, 38], ⟨368, true, (62691/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [64, 25, 26, 41, 90, 84, 39], ⟨378, true, (105947/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [64, 21, 86, 35, 42, 79, 4], ⟨467, true, (155613/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [64, 3, 35, 87, 44, 82, 81], ⟨456, true, (247573/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [65, 76, 29, 43, 45, 83, 82], ⟨457, true, (64589/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [64, 77, 85, 3, 18, 50], ⟨279, true, (36481/250000)⟩⟩]
def state90 : List Endpoint := [⟨279, true, (36481/250000)⟩, ⟨457, true, (64589/500000)⟩, ⟨456, true, (247573/1000000)⟩, ⟨467, true, (155613/1000000)⟩, ⟨378, true, (105947/500000)⟩, ⟨368, true, (62691/500000)⟩, ⟨689, true, (198673/500000)⟩, ⟨469, true, (382889/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨279, true, (36481/250000)⟩, ⟨457, true, (64589/500000)⟩, ⟨456, true, (247573/1000000)⟩, ⟨467, true, (155613/1000000)⟩, ⟨378, true, (105947/500000)⟩, ⟨368, true, (62691/500000)⟩, ⟨679, true, (26591/250000)⟩, ⟨27, true, (92241/500000)⟩, ⟨16, true, (77269/500000)⟩, ⟨46, true, (113237/1000000)⟩, ⟨189, true, (82309/250000)⟩, ⟨149, true, (154239/500000)⟩, ⟨239, true, (183407/500000)⟩, ⟨235, true, (359079/1000000)⟩, ⟨13, true, (170227/500000)⟩, ⟨34, true, (67201/200000)⟩, ⟨346, true, (129863/1000000)⟩, ⟨129, true, (122963/1000000)⟩, ⟨248, true, (111019/1000000)⟩, ⟨356, true, (173079/1000000)⟩, ⟨15, true, (17241/125000)⟩, ⟨56, true, (173937/500000)⟩, ⟨35, true, (142477/200000)⟩, ⟨145, false, (278200483373/500000000000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (417375570281/500000000000)⟩, ⟨13, false, (157891195289/250000000000)⟩, ⟨35, false, (424691/500000)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23150092737/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 9, 12, 13, 15, 16, 17, 19, 20, 21, 22, 29, 32, 33, 37, 40, 49, 53, 64, 65, 67, 68, 69, 70, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 37, 38, 1, 15, 22, 14], ⟨37, true, (99987/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [24, 38, 39, 2, 10, 22, 9], ⟨67, true, (40511/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [25, 39, 40, 3, 18, 21, 44], ⟨367, true, (56273/500000)⟩⟩, ⟨.polynomial 60, [0, 38], ⟨35, true, (178099/250000)⟩⟩, ⟨.polynomial 61, [49, 10], ⟨249, true, (353107/500000)⟩⟩, ⟨.polynomial 62, [50, 11], ⟨289, true, (353107/500000)⟩⟩, ⟨.polynomial 63, [13, 59, 52], ⟨25, true, (185241/500000)⟩⟩, ⟨.polynomial 64, [61, 15, 49], ⟨13, true, (170269/500000)⟩⟩]
def state91 : List Endpoint := [⟨13, true, (170269/500000)⟩, ⟨25, true, (185241/500000)⟩, ⟨289, true, (353107/500000)⟩, ⟨249, true, (353107/500000)⟩, ⟨35, true, (178099/250000)⟩, ⟨367, true, (56273/500000)⟩, ⟨67, true, (40511/250000)⟩, ⟨37, true, (99987/250000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 65, [62, 59, 13], ⟨38, true, (155691/500000)⟩⟩, ⟨.polynomial 66, [62, 7, 44], ⟨56, true, (87011/250000)⟩⟩, ⟨.polynomial 68, [58, 55, 13], ⟨247, true, (341613/1000000)⟩⟩, ⟨.polynomial 70, [57, 11, 45], ⟨259, true, (82981/250000)⟩⟩, ⟨.polynomial 73, [16, 53, 45], ⟨389, true, (198947/500000)⟩⟩, ⟨.polynomial 74, [14, 51, 50], ⟨145, true, (157589/500000)⟩⟩, ⟨.polynomial 101, [49, 48, 20], ⟨569, true, (73091/250000)⟩⟩, ⟨.polynomial 99, [72, 68, 8, 14, 46], ⟨27, true, (184631/1000000)⟩⟩]
def state92 : List Endpoint := [⟨27, true, (184631/1000000)⟩, ⟨569, true, (73091/250000)⟩, ⟨145, true, (157589/500000)⟩, ⟨389, true, (198947/500000)⟩, ⟨259, true, (82981/250000)⟩, ⟨247, true, (341613/1000000)⟩, ⟨56, true, (87011/250000)⟩, ⟨38, true, (155691/500000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 78, [8, 6, 70, 36, 47], ⟨16, true, (154641/1000000)⟩⟩, ⟨.polynomial 3, [73, 11, 72, 34, 43], ⟨29, true, (59921/500000)⟩⟩, ⟨.polynomial 6, [66, 6, 13, 65, 46], ⟨269, true, (69961/500000)⟩⟩, ⟨.polynomial 9, [15, 61, 73, 62, 49], ⟨356, true, (173081/1000000)⟩⟩, ⟨.polynomial 11, [38, 59, 15, 60, 48], ⟨489, true, (27537/250000)⟩⟩, ⟨.polynomial 14, [17, 67, 74, 34, 53], ⟨357, true, (149963/1000000)⟩⟩, ⟨.polynomial 18, [4, 33, 74, 17, 51], ⟨129, true, (61483/500000)⟩⟩, ⟨.polynomial 19, [35, 56, 17, 64, 47], ⟨279, true, (72963/500000)⟩⟩]
def state93 : List Endpoint := [⟨279, true, (72963/500000)⟩, ⟨129, true, (61483/500000)⟩, ⟨357, true, (149963/1000000)⟩, ⟨489, true, (27537/250000)⟩, ⟨356, true, (173081/1000000)⟩, ⟨269, true, (69961/500000)⟩, ⟨29, true, (59921/500000)⟩, ⟨16, true, (154641/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨279, true, (72963/500000)⟩, ⟨129, true, (61483/500000)⟩, ⟨357, true, (149963/1000000)⟩, ⟨489, true, (27537/250000)⟩, ⟨356, true, (173081/1000000)⟩, ⟨269, true, (69961/500000)⟩, ⟨16, true, (154641/1000000)⟩, ⟨27, true, (184631/1000000)⟩, ⟨569, true, (73091/250000)⟩, ⟨145, true, (157589/500000)⟩, ⟨389, true, (198947/500000)⟩, ⟨247, true, (341613/1000000)⟩, ⟨38, true, (155691/500000)⟩, ⟨289, true, (353107/500000)⟩, ⟨249, true, (353107/500000)⟩, ⟨35, true, (178099/250000)⟩, ⟨456, true, (247573/1000000)⟩, ⟨368, true, (62691/500000)⟩, ⟨189, true, (82309/250000)⟩, ⟨389, false, (341924956609/500000000000)⟩, ⟨289, false, (437463/500000)⟩, ⟨128, false, (417150514041/500000000000)⟩, ⟨249, false, (437463/500000)⟩, ⟨245, false, (69/100)⟩, ⟨25, false, (26579007027/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 15, 18, 19, 20, 26, 29, 34, 48, 49, 50, 51, 52, 56, 57, 58, 60, 62, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 91, [14, 25, 0, 3, 20], ⟨479, true, (46719/500000)⟩⟩, ⟨.polynomial 28, [19, 37, 14, 31, 2, 18, 22], ⟨369, true, (133901/1000000)⟩⟩, ⟨.polynomial 41, [42, 8, 32], ⟨13, true, (340641/1000000)⟩⟩, ⟨.polynomial 44, [39, 36, 7], ⟨235, true, (359081/1000000)⟩⟩, ⟨.polynomial 46, [40, 9, 2], ⟨239, true, (366823/1000000)⟩⟩, ⟨.polynomial 49, [37, 5, 31], ⟨259, true, (165963/500000)⟩⟩, ⟨.polynomial 87, [8, 35, 32], ⟨359, true, (335963/1000000)⟩⟩, ⟨.polynomial 102, [16], ⟨134, false, (342411/500000)⟩⟩]
def state94 : List Endpoint := [⟨134, false, (342411/500000)⟩, ⟨359, true, (335963/1000000)⟩, ⟨259, true, (165963/500000)⟩, ⟨239, true, (366823/1000000)⟩, ⟨235, true, (359081/1000000)⟩, ⟨13, true, (340641/1000000)⟩, ⟨369, true, (133901/1000000)⟩, ⟨479, true, (46719/500000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [32, 40, 47, 15, 23, 4], ⟨357, true, (37491/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [32, 25, 42, 43, 23, 3], ⟨269, true, (139923/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [32, 9, 10, 21, 45, 41, 20], ⟨378, true, (42409/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [30, 36, 40, 0, 6, 24], ⟨279, true, (145927/1000000)⟩⟩]
def state95 : List Endpoint := [⟨279, true, (145927/1000000)⟩, ⟨378, true, (42409/200000)⟩, ⟨269, true, (139923/1000000)⟩, ⟨357, true, (37491/250000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-155691/500000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-178099/250000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-340641/1000000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-366823/1000000),[])]
def factor7 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-353107/500000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-165963/500000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((342411/500000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-335963/1000000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-139923/1000000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-37491/250000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-145927/1000000),[])]
def factor19 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor24 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation31
def factor31 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor32 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-73091/250000),[])]
def factor33 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state95, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨38, true, (155691/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((155691/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (178099/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((178099/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (340641/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((340641/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (366823/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((366823/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (353107/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((353107/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (165963/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((165963/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, false, (342411/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((342411/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (335963/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((335963/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (139923/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((139923/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (37491/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((37491/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (145927/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((145927/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.projected_budgets.2.t2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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
  · have he := p.simple_cap_costs.1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨569, true, (73091/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((73091/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((130637/1000000),(464067/1000000)), ((125939/1000000),(236383/500000)), ((600437/1000000),(104517/125000)), ((436937/1000000),(192931/250000)), ((227047/500000),(104517/125000)), ((55667/100000),(217271/250000)), ((267881/1000000),(117901/200000)), ((9351/62500),(209173/500000)), ((67921/250000),(689373/1000000)), ((566371/1000000),(434859/500000)), ((831971/1000000),1), ((204183/1000000),(53897/100000)), ((125939/1000000),(248497/500000)), ((4039/5000),1)]

def box0 : Box := [((64199/500000),(117651/250000)), ((1001/8000),(482559/1000000)), ((291253/500000),(424691/500000)), ((212589/500000),(395319/500000)), ((446863/1000000),(424691/500000)), ((547481/1000000),(871649/1000000)), ((264359/1000000),(309679/500000)), ((128091/1000000),(28047/62500)), ((134541/500000),(177767/250000)), ((552383/1000000),(873327/1000000)), ((831339/1000000),1), ((180519/1000000),(286521/500000)), ((1001/8000),(260199/500000)), ((100709/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(64199/500000)⟩, ⟨1,1,true,(1001/8000)⟩, ⟨2,11,true,(180519/1000000)⟩, ⟨3,2,true,(291253/500000)⟩, ⟨4,0,false,(117651/250000)⟩, ⟨5,12,true,(1001/8000)⟩, ⟨6,1,false,(482559/1000000)⟩, ⟨7,10,true,(831339/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((64199/500000),(117651/250000)), ((1001/8000),(482559/1000000)), ((291253/500000),(847571/1000000)), ((212589/500000),(391629/500000)), ((450959/1000000),(424691/500000)), ((547481/1000000),(871593/1000000)), ((264359/1000000),(309679/500000)), ((128091/1000000),(28047/62500)), ((134541/500000),(177767/250000)), ((552383/1000000),(873327/1000000)), ((831339/1000000),1), ((180519/1000000),(567881/1000000)), ((1001/8000),(513419/1000000)), ((807217/1000000),1)]
def cutGroup1 : List Cut := [⟨7,13,true,(807217/1000000)⟩, ⟨8,4,true,(450959/1000000)⟩, ⟨8,12,false,(32341/62500)⟩, ⟨9,2,false,(847571/1000000)⟩, ⟨9,11,false,(567881/1000000)⟩, ⟨10,3,false,(391629/500000)⟩, ⟨11,12,false,(513419/1000000)⟩, ⟨12,5,false,(871593/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((64199/500000),(117651/250000)), ((1001/8000),(482559/1000000)), ((291253/500000),(847571/1000000)), ((212589/500000),(391629/500000)), ((450959/1000000),(424691/500000)), ((547481/1000000),(871593/1000000)), ((33131/125000),(615689/1000000)), ((66423/500000),(28047/62500)), ((67763/250000),(349593/500000)), ((69371/125000),(871593/1000000)), ((831339/1000000),1), ((180519/1000000),(567881/1000000)), ((1001/8000),(513419/1000000)), ((807217/1000000),1)]
def cutGroup2 : List Cut := [⟨13,7,true,(128729/1000000)⟩, ⟨14,6,false,(615689/1000000)⟩, ⟨15,6,true,(33131/125000)⟩, ⟨16,9,false,(871593/1000000)⟩, ⟨17,8,false,(349593/500000)⟩, ⟨18,8,true,(67763/250000)⟩, ⟨19,9,true,(69371/125000)⟩, ⟨20,7,true,(66423/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((128729/1000000),(117651/250000)), ((1001/8000),(482559/1000000)), ((291253/500000),(169141/200000)), ((425203/1000000),(391629/500000)), ((450959/1000000),(169141/200000)), ((547481/1000000),(435469/500000)), ((33131/125000),(615689/1000000)), ((66423/500000),(437497/1000000)), ((67763/250000),(349593/500000)), ((69371/125000),(871593/1000000)), ((831339/1000000),1), ((180519/1000000),(560501/1000000)), ((1001/8000),(513419/1000000)), ((807217/1000000),1)]
def cutGroup3 : List Cut := [⟨21,7,false,(437497/1000000)⟩, ⟨22,4,false,(847571/1000000)⟩, ⟨23,3,true,(425203/1000000)⟩, ⟨24,0,true,(128729/1000000)⟩, ⟨25,2,false,(169141/200000)⟩, ⟨25,11,false,(560501/1000000)⟩, ⟨26,4,false,(169141/200000)⟩, ⟨27,5,false,(435469/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((64547/500000),(117651/250000)), ((125363/1000000),(482559/1000000)), ((593891/1000000),(169141/200000)), ((425289/1000000),(391629/500000)), ((450959/1000000),(169141/200000)), ((54999/100000),(435469/500000)), ((33131/125000),(615689/1000000)), ((66423/500000),(437497/1000000)), ((67763/250000),(349593/500000)), ((69371/125000),(871593/1000000)), ((831339/1000000),1), ((12329/62500),(560501/1000000)), ((125301/1000000),(513419/1000000)), ((807217/1000000),1)]
def cutGroup4 : List Cut := [⟨28,12,true,(125301/1000000)⟩, ⟨29,1,true,(125301/1000000)⟩, ⟨30,3,true,(425289/1000000)⟩, ⟨31,5,true,(54999/100000)⟩, ⟨0,0,true,(64547/500000)⟩, ⟨1,1,true,(125363/1000000)⟩, ⟨2,11,true,(12329/62500)⟩, ⟨3,2,true,(593891/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((64547/500000),(468149/1000000)), ((125363/1000000),(239441/500000)), ((593891/1000000),(52581/62500)), ((213133/500000),(391629/500000)), ((452139/1000000),(169141/200000)), ((54999/100000),(435469/500000)), ((33131/125000),(615689/1000000)), ((66423/500000),(437497/1000000)), ((67763/250000),(349593/500000)), ((69371/125000),(871593/1000000)), ((831577/1000000),1), ((12329/62500),(560501/1000000)), ((125363/1000000),(513419/1000000)), ((201859/250000),1)]
def cutGroup5 : List Cut := [⟨4,0,false,(468149/1000000)⟩, ⟨5,12,true,(125363/1000000)⟩, ⟨6,1,false,(239441/500000)⟩, ⟨7,10,true,(831577/1000000)⟩, ⟨7,13,true,(201859/250000)⟩, ⟨8,4,true,(452139/1000000)⟩, ⟨9,2,false,(52581/62500)⟩, ⟨9,3,true,(213133/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((64547/500000),(468149/1000000)), ((125363/1000000),(239441/500000)), ((593891/1000000),(52581/62500)), ((213133/500000),(388511/500000)), ((452139/1000000),(169141/200000)), ((54999/100000),(174179/200000)), ((132643/500000),(606179/1000000)), ((66423/500000),(437497/1000000)), ((67763/250000),(349593/500000)), ((69371/125000),(174179/200000)), ((831577/1000000),1), ((12329/62500),(34641/62500)), ((125363/1000000),(63569/125000)), ((201859/250000),1)]
def cutGroup6 : List Cut := [⟨9,11,false,(34641/62500)⟩, ⟨10,3,false,(388511/500000)⟩, ⟨11,12,false,(254871/500000)⟩, ⟨12,5,false,(174179/200000)⟩, ⟨32,12,false,(63569/125000)⟩, ⟨14,6,false,(606179/1000000)⟩, ⟨15,6,true,(132643/500000)⟩, ⟨16,9,false,(174179/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((1299/10000),(468149/1000000)), ((125363/1000000),(239441/500000)), ((593891/1000000),(52581/62500)), ((213133/500000),(388511/500000)), ((452139/1000000),(52581/62500)), ((54999/100000),(174179/200000)), ((10651/40000),(606179/1000000)), ((146621/1000000),(213673/500000)), ((27129/100000),(173793/250000)), ((27849/50000),(174179/200000)), ((831577/1000000),1), ((12329/62500),(34641/62500)), ((125363/1000000),(63569/125000)), ((201859/250000),1)]
def cutGroup7 : List Cut := [⟨17,8,false,(173793/250000)⟩, ⟨18,8,true,(27129/100000)⟩, ⟨19,9,true,(27849/50000)⟩, ⟨20,7,true,(146621/1000000)⟩, ⟨21,7,false,(213673/500000)⟩, ⟨33,6,true,(10651/40000)⟩, ⟨22,4,false,(52581/62500)⟩, ⟨24,0,true,(1299/10000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((130271/1000000),(468149/1000000)), ((62847/500000),(239441/500000)), ((593891/1000000),(839589/1000000)), ((213133/500000),(388511/500000)), ((452139/1000000),(839589/1000000)), ((69279/125000),(86979/100000)), ((10651/40000),(606179/1000000)), ((146621/1000000),(213673/500000)), ((27129/100000),(173793/250000)), ((27849/50000),(174179/200000)), ((831577/1000000),1), ((12329/62500),(27401/50000)), ((62847/500000),(63569/125000)), ((201859/250000),1)]
def cutGroup8 : List Cut := [⟨25,2,false,(839589/1000000)⟩, ⟨25,11,false,(27401/50000)⟩, ⟨26,4,false,(839589/1000000)⟩, ⟨27,5,false,(86979/100000)⟩, ⟨28,12,true,(62847/500000)⟩, ⟨29,1,true,(62847/500000)⟩, ⟨31,5,true,(69279/125000)⟩, ⟨0,0,true,(130271/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((130271/1000000),(464067/1000000)), ((125757/1000000),(236383/500000)), ((600437/1000000),(839589/1000000)), ((213133/500000),(388511/500000)), ((452139/1000000),(839589/1000000)), ((69279/125000),(86979/100000)), ((10651/40000),(606179/1000000)), ((146621/1000000),(213673/500000)), ((27129/100000),(173793/250000)), ((27849/50000),(174179/200000)), ((831971/1000000),1), ((204183/1000000),(27401/50000)), ((125757/1000000),(63569/125000)), ((4039/5000),1)]
def cutGroup9 : List Cut := [⟨1,1,true,(125757/1000000)⟩, ⟨2,11,true,(204183/1000000)⟩, ⟨3,2,true,(600437/1000000)⟩, ⟨4,0,false,(464067/1000000)⟩, ⟨5,12,true,(125757/1000000)⟩, ⟨6,1,false,(236383/500000)⟩, ⟨7,10,true,(831971/1000000)⟩, ⟨7,13,true,(4039/5000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((130271/1000000),(464067/1000000)), ((125757/1000000),(236383/500000)), ((600437/1000000),(837651/1000000)), ((436937/1000000),(192931/250000)), ((227047/500000),(839589/1000000)), ((69279/125000),(434859/500000)), ((10651/40000),(606179/1000000)), ((146621/1000000),(213673/500000)), ((27129/100000),(173793/250000)), ((27849/50000),(174179/200000)), ((831971/1000000),1), ((204183/1000000),(136067/250000)), ((125757/1000000),(251813/500000)), ((4039/5000),1)]
def cutGroup10 : List Cut := [⟨8,4,true,(227047/500000)⟩, ⟨8,12,false,(507663/1000000)⟩, ⟨9,2,false,(837651/1000000)⟩, ⟨9,3,true,(436937/1000000)⟩, ⟨9,11,false,(136067/250000)⟩, ⟨10,3,false,(192931/250000)⟩, ⟨11,12,false,(251813/500000)⟩, ⟨12,5,false,(434859/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((130271/1000000),(464067/1000000)), ((125757/1000000),(236383/500000)), ((600437/1000000),(837651/1000000)), ((436937/1000000),(192931/250000)), ((227047/500000),(839589/1000000)), ((69279/125000),(434859/500000)), ((10651/40000),(117901/200000)), ((9351/62500),(209173/500000)), ((67921/250000),(689373/1000000)), ((566371/1000000),(434859/500000)), ((831971/1000000),1), ((204183/1000000),(136067/250000)), ((125757/1000000),(248497/500000)), ((4039/5000),1)]
def cutGroup11 : List Cut := [⟨32,12,false,(248497/500000)⟩, ⟨14,6,false,(117901/200000)⟩, ⟨16,9,false,(434859/500000)⟩, ⟨17,8,false,(689373/1000000)⟩, ⟨18,8,true,(67921/250000)⟩, ⟨19,9,true,(566371/1000000)⟩, ⟨20,7,true,(9351/62500)⟩, ⟨21,7,false,(209173/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((130637/1000000),(464067/1000000)), ((125757/1000000),(236383/500000)), ((600437/1000000),(104517/125000)), ((436937/1000000),(192931/250000)), ((227047/500000),(104517/125000)), ((69279/125000),(217271/250000)), ((267881/1000000),(117901/200000)), ((9351/62500),(209173/500000)), ((67921/250000),(689373/1000000)), ((566371/1000000),(434859/500000)), ((831971/1000000),1), ((204183/1000000),(53897/100000)), ((125939/1000000),(248497/500000)), ((4039/5000),1)]
def cutGroup12 : List Cut := [⟨33,6,true,(267881/1000000)⟩, ⟨22,4,false,(837651/1000000)⟩, ⟨24,0,true,(130637/1000000)⟩, ⟨25,2,false,(104517/125000)⟩, ⟨25,11,false,(53897/100000)⟩, ⟨26,4,false,(104517/125000)⟩, ⟨27,5,false,(217271/250000)⟩, ⟨28,12,true,(125939/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨29,1,true,(125939/1000000)⟩, ⟨31,5,true,(55667/100000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS hQRS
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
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
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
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
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  exact coordinate_bounds p hbox hs hstate95


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmmpppmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS hQRS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmmpppmpmp
