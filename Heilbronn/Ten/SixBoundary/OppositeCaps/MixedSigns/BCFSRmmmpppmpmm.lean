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

/-! The scalar contradiction of the BC/FS route Rmmmpppmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmpppmpmm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨589, false, (166436636083/250000000000)⟩, ⟨158, false, (392337031/488281250)⟩, ⟨489, false, (167428879619/250000000000)⟩, ⟨149, false, (524368262389/1000000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨359, false, (74793/100000)⟩, ⟨135, false, (27241/31250)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨259, false, (74793/100000)⟩, ⟨125, false, (41372267179/50000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (74793/100000)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨235, false, (74793/100000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨48, false, (362351/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨38, false, (6080315273/10742187500)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (4684509969/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (3103322801/31250000000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨345, true, (4009/31250)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (143289825163/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (28650879071/171875000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (288311971/1000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmmpppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (166436636083/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((166436636083/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (392337031/488281250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((392337031/488281250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (167428879619/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((167428879619/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (524368262389/1000000000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,8,9) true (438109/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((438109/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (74793/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((74793/100000))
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
    cap_seed hs (0,4,8) false (362351/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((362351/500000))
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
    cap_seed hs (0,2,3) true (4684509969/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((4684509969/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (28650879071/171875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmpm.Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-28650879071/171875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,4,8,9⟩
def clause : Clause := [[(1,[24, 289]), (-1,[28, 249]), (-1,[29, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 5 0 4 1 9
def clause : Clause := [[(-1,[14, 359]), (-1,[149, 35]), (-1,[19, 345]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 5 0 7 8 9
def clause : Clause := [[(1,[78, 359]), (-1,[789, 35]), (-1,[89, 357]), (-1,[79, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 9 0 3 5 8
def clause : Clause := [[(-1,[35, 489]), (-1,[358, 49]), (1,[58, 349]), (-1,[38, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.supportPent (7,9,1,6,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := earSupportTerms (5,9,1,0,3) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(1,[35, 16]), (-1,[13, 56]), (-1,[36, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 3 2 4 8 9
def clause : Clause := [[(-1,[248, 39]), (-1,[489, 23]), (1,[289, 34]), (-1,[249, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(-1,[257, 489]), (1,[578, 249]), (-1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 7 8 0 2 4 9
def clause : Clause := [[(-1,[24, 789]), (1,[249, 78]), (-1,[49, 278]), (-1,[29, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 7 9 0 3 4 8
def clause : Clause := [[(-1,[34, 789]), (-1,[348, 79]), (1,[48, 379]), (-1,[38, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 6 0 5 1 8
def clause : Clause := [[(-1,[15, 368]), (-1,[158, 36]), (1,[18, 356]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨4,2,5,6,9⟩
def clause : Clause := [[(-1,[245, 469]), (-1,[246, 459]), (1,[249, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [[(-1,[125, 36]), (-1,[156, 23]), (1,[126, 35]), (-1,[256, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C118

namespace C119
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [[(-1,[23, 57]), (-1,[25, 37]), (1,[27, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C1.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C1.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,9,1,6,3) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C64.terms (by
      have h := p.upper_area.1
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 5 9 1 0 3 true (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    signed_clause hs C118.terms (by
      have h := p.upper_area.2
      norm_num [C118.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [26, 37], ⟨367, false, (135931/500000)⟩⟩, ⟨.polynomial 1, [14, 63], ⟨679, false, (17273/62500)⟩⟩, ⟨.polynomial 2, [31, 86, 68], ⟨27, false, (63/125)⟩⟩, ⟨.polynomial 3, [29, 93, 88], ⟨356, false, (7808/15625)⟩⟩, ⟨.polynomial 4, [76, 71, 52], ⟨245, true, (142653/500000)⟩⟩, ⟨.polynomial 4, [20, 77, 72], ⟨456, false, (63/125)⟩⟩, ⟨.polynomial 5, [97, 89, 95, 92, 32], ⟨18, true, (59531/500000)⟩⟩, ⟨.polynomial 6, [99, 88, 98, 89, 30], ⟨15, true, (2729/25000)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (2729/25000)⟩, ⟨18, true, (59531/500000)⟩, ⟨456, false, (63/125)⟩, ⟨245, true, (142653/500000)⟩, ⟨356, false, (7808/15625)⟩, ⟨27, false, (63/125)⟩, ⟨679, false, (17273/62500)⟩, ⟨367, false, (135931/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [106, 71, 104, 77, 22], ⟨29, true, (20679/200000)⟩⟩, ⟨.polynomial 8, [103, 78, 0, 79, 39], ⟨289, true, (294553/1000000)⟩⟩, ⟨.polynomial 9, [85, 79, 84, 80, 20], ⟨234, true, (12909/125000)⟩⟩, ⟨.polynomial 10, [84, 78, 83, 79, 26], ⟨126, true, (102909/1000000)⟩⟩, ⟨.polynomial 11, [84, 76, 81, 79, 27], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 12, [105, 70, 102, 72, 40], ⟨358, true, (121741/1000000)⟩⟩, ⟨.polynomial 13, [107, 67, 104, 72, 39], ⟨346, true, (20639/200000)⟩⟩, ⟨.polynomial 14, [107, 68, 105, 70, 40], ⟨356, true, (8079/50000)⟩⟩]
def state1 : List Endpoint := [⟨356, true, (8079/50000)⟩, ⟨346, true, (20639/200000)⟩, ⟨358, true, (121741/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (102909/1000000)⟩, ⟨234, true, (12909/125000)⟩, ⟨289, true, (294553/1000000)⟩, ⟨29, true, (20679/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [5, 57, 85, 73, 25], ⟨248, true, (56783/500000)⟩⟩, ⟨.polynomial 16, [90, 58, 0, 60, 30], ⟨148, true, (7521/40000)⟩⟩, ⟨.polynomial 17, [76, 60, 74, 62, 21], ⟨347, true, (127239/1000000)⟩⟩, ⟨.polynomial 18, [111, 85, 103, 96, 48], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 19, [112, 58, 12, 74, 28], ⟨59, true, (54489/500000)⟩⟩, ⟨.polynomial 20, [112, 64, 102, 79, 27], ⟨14, true, (172279/1000000)⟩⟩, ⟨.polynomial 21, [112, 62, 107, 75, 18], ⟨16, true, (103847/1000000)⟩⟩, ⟨.polynomial 22, [112, 64, 101, 80, 28], ⟨48, true, (1691/12500)⟩⟩]
def state2 : List Endpoint := [⟨48, true, (1691/12500)⟩, ⟨16, true, (103847/1000000)⟩, ⟨14, true, (172279/1000000)⟩, ⟨59, true, (54489/500000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨347, true, (127239/1000000)⟩, ⟨148, true, (7521/40000)⟩, ⟨248, true, (56783/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [113, 65, 102, 81, 45], ⟨389, true, (64401/500000)⟩⟩, ⟨.polynomial 23, [16, 68, 106, 94, 45], ⟨129, true, (6961/62500)⟩⟩, ⟨.polynomial 24, [95, 58, 16, 68, 28], ⟨279, true, (5491/40000)⟩⟩, ⟨.polynomial 25, [85, 112, 80, 115, 12, 19, 53], ⟨146, true, (18301/100000)⟩⟩, ⟨.polynomial 26, [86, 112, 72, 120, 9, 20, 50], ⟨137, true, (4319/25000)⟩⟩, ⟨.polynomial 27, [79, 8, 61, 121, 4, 113, 48], ⟨379, true, (12509/125000)⟩⟩, ⟨.polynomial 28, [73, 125, 4, 117, 99, 7, 44], ⟨69, true, (15479/125000)⟩⟩, ⟨.polynomial 29, [14, 0, 72, 126, 100, 111, 41], ⟨46, true, (59661/500000)⟩⟩]
def state3 : List Endpoint := [⟨46, true, (59661/500000)⟩, ⟨69, true, (15479/125000)⟩, ⟨379, true, (12509/125000)⟩, ⟨137, true, (4319/25000)⟩, ⟨146, true, (18301/100000)⟩, ⟨279, true, (5491/40000)⟩, ⟨129, true, (6961/62500)⟩, ⟨389, true, (64401/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [75, 126, 6, 8, 101, 25, 46], ⟨89, true, (100287/500000)⟩⟩, ⟨.polynomial 31, [124, 100, 86, 130, 123, 101, 51], ⟨16, true, (105017/1000000)⟩⟩, ⟨.polynomial 32, [66, 29, 75, 100, 76, 99, 45], ⟨478, true, (104859/1000000)⟩⟩, ⟨.polynomial 33, [13, 89, 78, 127, 116, 94, 43], ⟨49, true, (290947/1000000)⟩⟩, ⟨.polynomial 34, [68, 128, 3, 16, 115, 22, 43], ⟨78, true, (683/5000)⟩⟩, ⟨.polynomial 35, [32, 90, 104, 95, 109, 92, 54], ⟨456, true, (82901/500000)⟩⟩, ⟨.polynomial 36, [110, 9, 100, 96, 109, 91, 55], ⟨467, true, (25281/200000)⟩⟩, ⟨.polynomial 37, [82, 115, 13, 24, 108, 92, 53], ⟨369, true, (7283/62500)⟩⟩]
def state4 : List Endpoint := [⟨369, true, (7283/62500)⟩, ⟨467, true, (25281/200000)⟩, ⟨456, true, (82901/500000)⟩, ⟨78, true, (683/5000)⟩, ⟨49, true, (290947/1000000)⟩, ⟨478, true, (104859/1000000)⟩, ⟨16, true, (105017/1000000)⟩, ⟨89, true, (100287/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨369, true, (7283/62500)⟩, ⟨467, true, (25281/200000)⟩, ⟨456, true, (82901/500000)⟩, ⟨78, true, (683/5000)⟩, ⟨49, true, (290947/1000000)⟩, ⟨478, true, (104859/1000000)⟩, ⟨16, true, (105017/1000000)⟩, ⟨46, true, (59661/500000)⟩, ⟨69, true, (15479/125000)⟩, ⟨379, true, (12509/125000)⟩, ⟨146, true, (18301/100000)⟩, ⟨279, true, (5491/40000)⟩, ⟨129, true, (6961/62500)⟩, ⟨14, true, (172279/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨347, true, (127239/1000000)⟩, ⟨148, true, (7521/40000)⟩, ⟨248, true, (56783/500000)⟩, ⟨356, true, (8079/50000)⟩, ⟨358, true, (121741/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (102909/1000000)⟩, ⟨29, true, (20679/200000)⟩, ⟨15, true, (2729/25000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨679, false, (17273/62500)⟩, ⟨367, false, (135931/500000)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨158, false, (392337031/488281250)⟩, ⟨489, false, (167428879619/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨359, false, (74793/100000)⟩, ⟨135, false, (27241/31250)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨125, false, (41372267179/50000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (74793/100000)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨235, false, (74793/100000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨38, false, (6080315273/10742187500)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (4684509969/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨345, true, (4009/31250)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 18, 20, 21, 22, 23, 24, 26, 27, 28, 31, 32, 34, 37, 38, 39, 40, 41, 42, 44, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102, 106, 107, 109, 112, 113, 115, 116, 120, 121, 124, 125, 129, 130, 131, 132, 134, 135, 136, 137, 139] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [17, 0, 65, 89, 85, 73, 36], ⟨346, true, (947/8000)⟩⟩, ⟨.polynomial 39, [102, 69, 84, 14, 93, 88, 32], ⟨27, true, (76859/500000)⟩⟩, ⟨.polynomial 40, [95, 70, 63, 15, 94, 12, 33], ⟨67, true, (105041/1000000)⟩⟩, ⟨.polynomial 41, [100, 71, 26, 18, 99, 74, 37], ⟨47, true, (119739/1000000)⟩⟩, ⟨.polynomial 42, [101, 69, 23, 8, 98, 73, 39], ⟨58, true, (1551/5000)⟩⟩, ⟨.polynomial 43, [24, 11, 0, 80, 99, 69, 55], ⟨168, true, (137057/1000000)⟩⟩, ⟨.polynomial 44, [93, 63, 73, 88, 18, 7, 44], ⟨167, true, (96301/1000000)⟩⟩, ⟨.polynomial 45, [94, 63, 74, 87, 19, 12, 45], ⟨178, true, (152787/1000000)⟩⟩]
def state5 : List Endpoint := [⟨178, true, (152787/1000000)⟩, ⟨167, true, (96301/1000000)⟩, ⟨168, true, (137057/1000000)⟩, ⟨58, true, (1551/5000)⟩, ⟨47, true, (119739/1000000)⟩, ⟨67, true, (105041/1000000)⟩, ⟨27, true, (76859/500000)⟩, ⟨346, true, (947/8000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [105, 66, 31, 17, 104, 67, 42], ⟨79, true, (116337/1000000)⟩⟩, ⟨.polynomial 47, [106, 65, 28, 0, 103, 68, 53], ⟨379, true, (24171/200000)⟩⟩, ⟨.polynomial 48, [109, 17, 96], ⟨24, true, (152661/500000)⟩⟩, ⟨.polynomial 49, [9, 103, 94], ⟨25, true, (169859/500000)⟩⟩, ⟨.polynomial 50, [107, 18, 87], ⟨13, true, (291017/1000000)⟩⟩, ⟨.polynomial 51, [108, 21, 13], ⟨39, true, (4167/12500)⟩⟩, ⟨.polynomial 52, [106, 11, 75], ⟨56, true, (291041/1000000)⟩⟩, ⟨.polynomial 53, [107, 18, 75], ⟨58, true, (1613/5000)⟩⟩]
def state6 : List Endpoint := [⟨58, true, (1613/5000)⟩, ⟨56, true, (291041/1000000)⟩, ⟨39, true, (4167/12500)⟩, ⟨13, true, (291017/1000000)⟩, ⟨25, true, (169859/500000)⟩, ⟨24, true, (152661/500000)⟩, ⟨379, true, (24171/200000)⟩, ⟨79, true, (116337/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [105, 100, 34], ⟨235, true, (17379/50000)⟩⟩, ⟨.polynomial 55, [103, 101, 19], ⟨245, true, (175901/500000)⟩⟩, ⟨.polynomial 56, [104, 100, 19], ⟨247, true, (62481/200000)⟩⟩, ⟨.polynomial 57, [102, 30, 78], ⟨259, true, (12931/40000)⟩⟩, ⟨.polynomial 58, [41, 101, 14], ⟨128, true, (166483/500000)⟩⟩, ⟨.polynomial 59, [35, 11, 80], ⟨359, true, (172499/500000)⟩⟩, ⟨.polynomial 60, [27, 88, 78], ⟨489, true, (290859/1000000)⟩⟩, ⟨.polynomial 61, [86, 84, 16], ⟨156, true, (282301/1000000)⟩⟩]
def state7 : List Endpoint := [⟨156, true, (282301/1000000)⟩, ⟨489, true, (290859/1000000)⟩, ⟨359, true, (172499/500000)⟩, ⟨128, true, (166483/500000)⟩, ⟨259, true, (12931/40000)⟩, ⟨247, true, (62481/200000)⟩, ⟨245, true, (175901/500000)⟩, ⟨235, true, (17379/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 62, [87, 84, 16], ⟨158, true, (338787/1000000)⟩⟩, ⟨.polynomial 63, [51, 52], ⟨379, false, (75279/200000)⟩⟩, ⟨.polynomial 64, [98], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [81, 113, 34, 126, 80, 73], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [82, 114, 35, 127, 122, 116, 105], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [82, 112, 121, 27, 131, 79], ⟨37, false, (312097/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [83, 113, 122, 28, 85, 73], ⟨237, false, (298413/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [84, 114, 123, 29, 85, 71], ⟨247, false, (597/1000)⟩⟩]
def state8 : List Endpoint := [⟨247, false, (597/1000)⟩, ⟨237, false, (298413/500000)⟩, ⟨37, false, (312097/500000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨379, false, (75279/200000)⟩, ⟨158, true, (338787/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [85, 115, 124, 30, 129, 15], ⟨357, true, (70193/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [85, 114, 123, 132, 46, 120, 49], ⟨146, true, (28439/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 115, 124, 133, 30, 15, 39], ⟨467, true, (143201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [85, 53, 20, 130, 22, 58], ⟨16, true, (13601/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [85, 111, 0, 131, 20, 55, 11], ⟨568, true, (181083/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [83, 108, 129, 33, 128, 104, 99], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [10, 99, 35, 130, 132, 57, 9], ⟨378, true, (17973/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [81, 114, 60, 128, 21, 118, 111], ⟨456, true, (181427/1000000)⟩⟩]
def state9 : List Endpoint := [⟨456, true, (181427/1000000)⟩, ⟨378, true, (17973/125000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨568, true, (181083/1000000)⟩, ⟨16, true, (13601/125000)⟩, ⟨467, true, (143201/1000000)⟩, ⟨146, true, (28439/125000)⟩, ⟨357, true, (70193/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨456, true, (181427/1000000)⟩, ⟨378, true, (17973/125000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨568, true, (181083/1000000)⟩, ⟨467, true, (143201/1000000)⟩, ⟨146, true, (28439/125000)⟩, ⟨357, true, (70193/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨237, false, (298413/500000)⟩, ⟨37, false, (312097/500000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨379, false, (75279/200000)⟩, ⟨156, true, (282301/1000000)⟩, ⟨489, true, (290859/1000000)⟩, ⟨359, true, (172499/500000)⟩, ⟨128, true, (166483/500000)⟩, ⟨259, true, (12931/40000)⟩, ⟨56, true, (291041/1000000)⟩, ⟨39, true, (4167/12500)⟩, ⟨13, true, (291017/1000000)⟩, ⟨25, true, (169859/500000)⟩, ⟨24, true, (152661/500000)⟩, ⟨379, true, (24171/200000)⟩, ⟨79, true, (116337/1000000)⟩, ⟨178, true, (152787/1000000)⟩, ⟨168, true, (137057/1000000)⟩, ⟨346, true, (947/8000)⟩, ⟨369, true, (7283/62500)⟩, ⟨46, true, (59661/500000)⟩, ⟨279, true, (5491/40000)⟩, ⟨129, true, (6961/62500)⟩, ⟨248, true, (56783/500000)⟩, ⟨356, true, (8079/50000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (102909/1000000)⟩, ⟨29, true, (20679/200000)⟩, ⟨15, true, (2729/25000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨158, false, (392337031/488281250)⟩, ⟨489, false, (167428879619/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨359, false, (74793/100000)⟩, ⟨135, false, (27241/31250)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨125, false, (41372267179/50000000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (74793/100000)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨38, false, (6080315273/10742187500)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨345, true, (4009/31250)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 25, 26, 27, 28, 29, 30, 31, 32, 34, 39, 40, 47, 51, 52, 57, 58, 60, 61, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 99, 100, 101, 102, 103, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 135, 137, 138, 139, 140, 142] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [55, 81, 36, 95, 86, 1, 26], ⟨678, true, (164263/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 82, 37, 96, 32, 25, 3], ⟨679, true, (60617/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,9, true⟩, [10, 82, 90, 97, 39, 22, 27], ⟨69, true, (28249/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [57, 32, 38, 98, 106, 24, 100], ⟨16, true, (3193/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [57, 4, 94, 96, 95, 22], ⟨269, true, (13711/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [58, 5, 95, 97, 56, 81], ⟨469, false, (313743/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [59, 6, 96, 98, 56, 50], ⟨156, false, (340043/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [14, 11, 95, 99, 39, 81, 9], ⟨169, true, (13853/100000)⟩⟩]
def state10 : List Endpoint := [⟨169, true, (13853/100000)⟩, ⟨156, false, (340043/500000)⟩, ⟨469, false, (313743/500000)⟩, ⟨269, true, (13711/100000)⟩, ⟨16, true, (3193/25000)⟩, ⟨69, true, (28249/200000)⟩, ⟨679, true, (60617/500000)⟩, ⟨678, true, (164263/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [54, 76, 32, 14, 91, 85, 23], ⟨478, true, (65069/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [53, 81, 84, 87, 32, 31, 112], ⟨27, true, (169019/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 82, 85, 88, 40, 29, 6], ⟨67, true, (2983/20000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [5, 9, 84, 15, 102, 6], ⟨279, true, (77203/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [55, 79, 85, 3, 105, 29, 44], ⟨127, true, (192911/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [56, 80, 86, 4, 18, 40, 5], ⟨167, true, (9369/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [7, 0, 84, 86, 99, 98, 42], ⟨347, true, (6573/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [56, 82, 83, 84, 49, 25, 44], ⟨367, true, (30759/250000)⟩⟩]
def state11 : List Endpoint := [⟨367, true, (30759/250000)⟩, ⟨347, true, (6573/40000)⟩, ⟨167, true, (9369/62500)⟩, ⟨127, true, (192911/1000000)⟩, ⟨279, true, (77203/500000)⟩, ⟨67, true, (2983/20000)⟩, ⟨27, true, (169019/1000000)⟩, ⟨478, true, (65069/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [57, 83, 84, 85, 30, 43, 8], ⟨167, true, (9847/62500)⟩⟩, ⟨.polynomial 65, [117, 77], ⟨58, true, (77921/200000)⟩⟩, ⟨.polynomial 66, [34, 80], ⟨59, true, (27989/250000)⟩⟩, ⟨.polynomial 0, [3, 89], ⟨35, true, (361443/500000)⟩⟩, ⟨.polynomial 1, [108, 18], ⟨249, true, (180271/250000)⟩⟩, ⟨.polynomial 2, [11, 119, 110], ⟨25, true, (355019/1000000)⟩⟩, ⟨.polynomial 67, [121, 18, 103], ⟨13, true, (7843/25000)⟩⟩, ⟨.polynomial 68, [122, 119, 33], ⟨38, true, (304069/1000000)⟩⟩]
def state12 : List Endpoint := [⟨38, true, (304069/1000000)⟩, ⟨13, true, (7843/25000)⟩, ⟨25, true, (355019/1000000)⟩, ⟨249, true, (180271/250000)⟩, ⟨35, true, (361443/500000)⟩, ⟨59, true, (27989/250000)⟩, ⟨58, true, (77921/200000)⟩, ⟨167, true, (9847/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨38, true, (304069/1000000)⟩, ⟨13, true, (7843/25000)⟩, ⟨25, true, (355019/1000000)⟩, ⟨249, true, (180271/250000)⟩, ⟨35, true, (361443/500000)⟩, ⟨59, true, (27989/250000)⟩, ⟨58, true, (77921/200000)⟩, ⟨167, true, (9847/62500)⟩, ⟨347, true, (6573/40000)⟩, ⟨127, true, (192911/1000000)⟩, ⟨279, true, (77203/500000)⟩, ⟨67, true, (2983/20000)⟩, ⟨478, true, (65069/500000)⟩, ⟨469, false, (313743/500000)⟩, ⟨269, true, (13711/100000)⟩, ⟨69, true, (28249/200000)⟩, ⟨679, true, (60617/500000)⟩, ⟨678, true, (164263/1000000)⟩, ⟨456, true, (181427/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨568, true, (181083/1000000)⟩, ⟨467, true, (143201/1000000)⟩, ⟨357, true, (70193/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨379, false, (75279/200000)⟩, ⟨24, true, (152661/500000)⟩, ⟨379, true, (24171/200000)⟩, ⟨346, true, (947/8000)⟩, ⟨369, true, (7283/62500)⟩, ⟨46, true, (59661/500000)⟩, ⟨129, true, (6961/62500)⟩, ⟨248, true, (56783/500000)⟩, ⟨15, true, (2729/25000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨158, false, (392337031/488281250)⟩, ⟨489, false, (167428879619/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨139, false, (344249458663/500000000000)⟩, ⟨135, false, (27241/31250)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (74793/100000)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (22194875893/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13700760951/31250000000)⟩, ⟨345, true, (4009/31250)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 18, 19, 21, 22, 23, 24, 26, 27, 28, 30, 31, 33, 34, 35, 36, 37, 47, 48, 52, 53, 54, 56, 57, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [89, 15, 32], ⟨39, true, (350773/1000000)⟩⟩, ⟨.polynomial 70, [89, 12, 65], ⟨56, true, (6703/20000)⟩⟩, ⟨.polynomial 71, [87, 16, 34], ⟨239, true, (173319/500000)⟩⟩, ⟨.polynomial 4, [85, 84, 21], ⟨245, true, (367427/1000000)⟩⟩, ⟨.polynomial 72, [86, 83, 25], ⟨247, true, (329201/1000000)⟩⟩, ⟨.polynomial 73, [52, 0, 72], ⟨279, false, (454017/1000000)⟩⟩, ⟨.polynomial 74, [86, 15, 72], ⟨125, true, (378911/1000000)⟩⟩, ⟨.polynomial 75, [88, 85, 27], ⟨258, true, (367083/1000000)⟩⟩]
def state13 : List Endpoint := [⟨258, true, (367083/1000000)⟩, ⟨125, true, (378911/1000000)⟩, ⟨279, false, (454017/1000000)⟩, ⟨247, true, (329201/1000000)⟩, ⟨245, true, (367427/1000000)⟩, ⟨239, true, (173319/500000)⟩, ⟨56, true, (6703/20000)⟩, ⟨39, true, (350773/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 76, [88, 18, 71], ⟨259, true, (170203/500000)⟩⟩, ⟨.polynomial 77, [88, 87, 26], ⟨278, true, (350263/1000000)⟩⟩, ⟨.polynomial 78, [32, 40, 73], ⟨359, true, (354241/1000000)⟩⟩, ⟨.polynomial 79, [79, 78, 30], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 80, [24, 79, 74], ⟨489, true, (158069/500000)⟩⟩, ⟨.polynomial 81, [79, 77, 20], ⟨156, true, (5368/15625)⟩⟩, ⟨.polynomial 82, [78, 77, 30], ⟨569, true, (153617/500000)⟩⟩, ⟨.polynomial 83, [16, 13, 104, 51, 72], ⟨16, true, (66131/500000)⟩⟩]
def state14 : List Endpoint := [⟨16, true, (66131/500000)⟩, ⟨569, true, (153617/500000)⟩, ⟨156, true, (5368/15625)⟩, ⟨489, true, (158069/500000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨359, true, (354241/1000000)⟩, ⟨278, true, (350263/1000000)⟩, ⟨259, true, (170203/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 5, [17, 22, 16, 52, 73], ⟨18, true, (178291/1000000)⟩⟩, ⟨.polynomial 6, [21, 104, 18, 22, 72], ⟨15, true, (12347/100000)⟩⟩, ⟨.polynomial 7, [47, 52, 110, 21, 66], ⟨29, true, (115481/1000000)⟩⟩, ⟨.polynomial 9, [103, 22, 16, 54, 65], ⟨234, true, (121461/1000000)⟩⟩, ⟨.polynomial 10, [103, 101, 102, 13, 69], ⟨126, true, (115353/1000000)⟩⟩, ⟨.polynomial 11, [103, 12, 24, 102, 70], ⟨269, true, (14307/100000)⟩⟩, ⟨.polynomial 12, [26, 97, 22, 99, 80], ⟨358, true, (64451/500000)⟩⟩, ⟨.polynomial 14, [27, 96, 112, 97, 79], ⟨356, true, (165681/1000000)⟩⟩]
def state15 : List Endpoint := [⟨356, true, (165681/1000000)⟩, ⟨358, true, (64451/500000)⟩, ⟨269, true, (14307/100000)⟩, ⟨126, true, (115353/1000000)⟩, ⟨234, true, (121461/1000000)⟩, ⟨29, true, (115481/1000000)⟩, ⟨15, true, (12347/100000)⟩, ⟨18, true, (178291/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 15, [4, 11, 27, 99, 69], ⟨248, true, (128291/1000000)⟩⟩, ⟨.polynomial 20, [26, 13, 112, 101, 68], ⟨14, true, (49443/250000)⟩⟩, ⟨.polynomial 84, [21, 88, 16, 93, 20], ⟨478, true, (6959/50000)⟩⟩, ⟨.polynomial 23, [8, 15, 114, 30, 80], ⟨129, true, (60927/500000)⟩⟩, ⟨.polynomial 85, [31, 44, 6, 95, 41], ⟨279, true, (80261/500000)⟩⟩, ⟨.polynomial 86, [4, 28, 16, 122, 32, 29, 75], ⟨34, true, (167573/500000)⟩⟩, ⟨.polynomial 28, [18, 121, 2, 63, 33, 14, 78], ⟨69, true, (1579/10000)⟩⟩, ⟨.polynomial 29, [6, 0, 18, 122, 34, 117, 77], ⟨46, true, (133207/1000000)⟩⟩]
def state16 : List Endpoint := [⟨46, true, (133207/1000000)⟩, ⟨69, true, (1579/10000)⟩, ⟨34, true, (167573/500000)⟩, ⟨279, true, (80261/500000)⟩, ⟨129, true, (60927/500000)⟩, ⟨478, true, (6959/50000)⟩, ⟨14, true, (49443/250000)⟩, ⟨248, true, (128291/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 33, [6, 21, 20, 36, 119, 109, 76], ⟨49, true, (346211/1000000)⟩⟩, ⟨.polynomial 37, [21, 118, 5, 64, 36, 106, 81], ⟨369, true, (125419/1000000)⟩⟩, ⟨.polynomial 38, [9, 0, 21, 119, 37, 59, 80], ⟨346, true, (74541/500000)⟩⟩, ⟨.polynomial 39, [37, 103, 115, 9, 123, 118, 77], ⟨27, true, (170529/1000000)⟩⟩, ⟨.polynomial 41, [40, 104, 18, 44, 37, 107, 80], ⟨47, true, (133867/1000000)⟩⟩, ⟨.polynomial 87, [117, 24, 27, 106, 29, 104, 84], ⟨578, true, (109691/1000000)⟩⟩, ⟨.polynomial 43, [15, 22, 44, 111, 38, 24, 95], ⟨168, true, (1131/6250)⟩⟩, ⟨.polynomial 88, [68, 101, 6, 29, 20, 12, 86], ⟨78, true, (37829/200000)⟩⟩]
def state17 : List Endpoint := [⟨78, true, (37829/200000)⟩, ⟨168, true, (1131/6250)⟩, ⟨578, true, (109691/1000000)⟩, ⟨47, true, (133867/1000000)⟩, ⟨27, true, (170529/1000000)⟩, ⟨346, true, (74541/500000)⟩, ⟨369, true, (125419/1000000)⟩, ⟨49, true, (346211/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨78, true, (37829/200000)⟩, ⟨168, true, (1131/6250)⟩, ⟨578, true, (109691/1000000)⟩, ⟨47, true, (133867/1000000)⟩, ⟨27, true, (170529/1000000)⟩, ⟨346, true, (74541/500000)⟩, ⟨369, true, (125419/1000000)⟩, ⟨46, true, (133207/1000000)⟩, ⟨34, true, (167573/500000)⟩, ⟨279, true, (80261/500000)⟩, ⟨129, true, (60927/500000)⟩, ⟨478, true, (6959/50000)⟩, ⟨14, true, (49443/250000)⟩, ⟨248, true, (128291/1000000)⟩, ⟨356, true, (165681/1000000)⟩, ⟨358, true, (64451/500000)⟩, ⟨269, true, (14307/100000)⟩, ⟨126, true, (115353/1000000)⟩, ⟨15, true, (12347/100000)⟩, ⟨18, true, (178291/1000000)⟩, ⟨16, true, (66131/500000)⟩, ⟨569, true, (153617/500000)⟩, ⟨156, true, (5368/15625)⟩, ⟨149, true, (304069/1000000)⟩, ⟨278, true, (350263/1000000)⟩, ⟨247, true, (329201/1000000)⟩, ⟨245, true, (367427/1000000)⟩, ⟨56, true, (6703/20000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨13, true, (7843/25000)⟩, ⟨249, true, (180271/250000)⟩, ⟨35, true, (361443/500000)⟩, ⟨67, true, (2983/20000)⟩, ⟨469, false, (313743/500000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨379, false, (75279/200000)⟩, ⟨379, true, (24171/200000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨158, false, (392337031/488281250)⟩, ⟨489, false, (167428879619/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨135, false, (27241/31250)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (74793/100000)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (4009/31250)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 28, 30, 35, 36, 38, 40, 41, 43, 44, 51, 53, 59, 63, 64, 66, 67, 68, 70, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [84, 65, 23, 24, 10, 11, 50], ⟨178, true, (95763/500000)⟩⟩, ⟨.polynomial 89, [9, 35, 13, 41, 30, 71, 39], ⟨79, true, (128499/1000000)⟩⟩, ⟨.polynomial 90, [10, 67, 79, 0, 30, 72, 41], ⟨48, true, (189687/1000000)⟩⟩, ⟨.polynomial 46, [34, 37, 21, 43, 32, 69, 50], ⟨79, true, (74249/500000)⟩⟩, ⟨.polynomial 47, [35, 69, 19, 0, 32, 70, 59], ⟨379, true, (132399/1000000)⟩⟩, ⟨.polynomial 48, [97, 12, 88], ⟨24, true, (319207/1000000)⟩⟩, ⟨.polynomial 91, [96, 13, 11], ⟨34, true, (375289/1000000)⟩⟩, ⟨.polynomial 92, [67, 97, 34], ⟨356, false, (221781/500000)⟩⟩]
def state18 : List Endpoint := [⟨356, false, (221781/500000)⟩, ⟨34, true, (375289/1000000)⟩, ⟨24, true, (319207/1000000)⟩, ⟨379, true, (132399/1000000)⟩, ⟨79, true, (74249/500000)⟩, ⟨48, true, (189687/1000000)⟩, ⟨79, true, (128499/1000000)⟩, ⟨178, true, (95763/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 50, [98, 28, 84], ⟨13, true, (159131/500000)⟩⟩, ⟨.polynomial 53, [98, 9, 11], ⟨58, true, (97959/250000)⟩⟩, ⟨.polynomial 54, [96, 92, 24], ⟨235, true, (351681/1000000)⟩⟩, ⟨.polynomial 57, [92, 20, 77], ⟨259, true, (173261/500000)⟩⟩, ⟨.polynomial 58, [29, 91, 13], ⟨128, true, (389313/1000000)⟩⟩, ⟨.polynomial 60, [24, 83, 78], ⟨489, true, (16259/50000)⟩⟩, ⟨.polynomial 62, [83, 16, 13], ⟨158, true, (394217/1000000)⟩⟩, ⟨.polynomial 93, [36, 52], ⟨59, true, (127939/1000000)⟩⟩]
def state19 : List Endpoint := [⟨59, true, (127939/1000000)⟩, ⟨158, true, (394217/1000000)⟩, ⟨489, true, (16259/50000)⟩, ⟨128, true, (389313/1000000)⟩, ⟨259, true, (173261/500000)⟩, ⟨235, true, (351681/1000000)⟩, ⟨58, true, (97959/250000)⟩, ⟨13, true, (159131/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [80, 99, 23, 108, 44, 101, 93], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [80, 98, 106, 21, 48, 6], ⟨357, true, (2263/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 97, 105, 110, 21, 43, 29], ⟨467, true, (33691/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [79, 33, 46, 109, 10, 37], ⟨16, true, (27107/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [79, 96, 0, 110, 10, 35, 5], ⟨568, true, (25489/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [78, 95, 110, 24, 109, 44, 89], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [59, 89, 54, 111, 50, 37, 5], ⟨378, true, (75879/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [77, 99, 40, 109, 49, 101, 98], ⟨456, true, (91823/500000)⟩⟩]
def state20 : List Endpoint := [⟨456, true, (91823/500000)⟩, ⟨378, true, (75879/500000)⟩, ⟨179, true, (15181/125000)⟩, ⟨568, true, (25489/125000)⟩, ⟨16, true, (27107/200000)⟩, ⟨467, true, (33691/200000)⟩, ⟨357, true, (2263/15625)⟩, ⟨368, true, (15181/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [78, 100, 41, 110, 48, 1, 23], ⟨678, true, (23199/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 101, 42, 111, 34, 20, 3], ⟨679, true, (5157/40000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [79, 32, 42, 112, 119, 17, 114], ⟨16, true, (136089/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [79, 3, 109, 110, 57, 15], ⟨269, true, (71947/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [63, 9, 108, 111, 38, 51, 6], ⟨169, true, (150011/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [75, 98, 100, 103, 36, 56, 2], ⟨67, true, (167127/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [76, 99, 101, 104, 27, 20, 49], ⟨78, true, (107771/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [64, 5, 101, 12, 61, 3], ⟨279, true, (84741/500000)⟩⟩]
def state21 : List Endpoint := [⟨279, true, (84741/500000)⟩, ⟨78, true, (107771/500000)⟩, ⟨67, true, (167127/1000000)⟩, ⟨169, true, (150011/1000000)⟩, ⟨269, true, (71947/500000)⟩, ⟨16, true, (136089/1000000)⟩, ⟨679, true, (5157/40000)⟩, ⟨678, true, (23199/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [77, 97, 102, 43, 116, 19, 42], ⟨127, true, (208303/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [77, 32, 35, 102, 64, 24, 61], ⟨37, true, (101459/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [77, 99, 100, 36, 48, 17, 40], ⟨367, true, (128281/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [78, 100, 101, 37, 57, 36, 6], ⟨167, true, (18137/100000)⟩⟩, ⟨.polynomial 0, [1, 103], ⟨35, true, (728131/1000000)⟩⟩, ⟨.polynomial 1, [117, 11], ⟨249, true, (29151/40000)⟩⟩, ⟨.polynomial 94, [98, 4, 127], ⟨357, false, (93219/250000)⟩⟩, ⟨.polynomial 67, [129, 12, 115], ⟨13, true, (322089/1000000)⟩⟩]
def state22 : List Endpoint := [⟨13, true, (322089/1000000)⟩, ⟨357, false, (93219/250000)⟩, ⟨249, true, (29151/40000)⟩, ⟨35, true, (728131/1000000)⟩, ⟨167, true, (18137/100000)⟩, ⟨367, true, (128281/1000000)⟩, ⟨37, true, (101459/250000)⟩, ⟨127, true, (208303/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨13, true, (322089/1000000)⟩, ⟨357, false, (93219/250000)⟩, ⟨249, true, (29151/40000)⟩, ⟨35, true, (728131/1000000)⟩, ⟨167, true, (18137/100000)⟩, ⟨367, true, (128281/1000000)⟩, ⟨37, true, (101459/250000)⟩, ⟨127, true, (208303/1000000)⟩, ⟨279, true, (84741/500000)⟩, ⟨78, true, (107771/500000)⟩, ⟨67, true, (167127/1000000)⟩, ⟨269, true, (71947/500000)⟩, ⟨679, true, (5157/40000)⟩, ⟨678, true, (23199/125000)⟩, ⟨456, true, (91823/500000)⟩, ⟨378, true, (75879/500000)⟩, ⟨179, true, (15181/125000)⟩, ⟨568, true, (25489/125000)⟩, ⟨467, true, (33691/200000)⟩, ⟨357, true, (2263/15625)⟩, ⟨368, true, (15181/125000)⟩, ⟨59, true, (127939/1000000)⟩, ⟨158, true, (394217/1000000)⟩, ⟨489, true, (16259/50000)⟩, ⟨235, true, (351681/1000000)⟩, ⟨356, false, (221781/500000)⟩, ⟨34, true, (375289/1000000)⟩, ⟨24, true, (319207/1000000)⟩, ⟨379, true, (132399/1000000)⟩, ⟨79, true, (74249/500000)⟩, ⟨178, true, (95763/500000)⟩, ⟨578, true, (109691/1000000)⟩, ⟨346, true, (74541/500000)⟩, ⟨369, true, (125419/1000000)⟩, ⟨46, true, (133207/1000000)⟩, ⟨129, true, (60927/500000)⟩, ⟨248, true, (128291/1000000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨379, false, (75279/200000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨158, false, (392337031/488281250)⟩, ⟨489, false, (167428879619/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨135, false, (27241/31250)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (4009/31250)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 29, 32, 33, 34, 35, 36, 39, 42, 45, 46, 47, 50, 53, 73, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 68, [90, 87, 20], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 70, [90, 11, 68], ⟨56, true, (353127/1000000)⟩⟩, ⟨.polynomial 95, [91, 11, 33], ⟨58, true, (418233/1000000)⟩⟩, ⟨.polynomial 96, [89, 83, 8], ⟨237, true, (314281/1000000)⟩⟩, ⟨.polynomial 71, [90, 15, 37], ⟨239, true, (362313/1000000)⟩⟩, ⟨.polynomial 4, [88, 87, 19], ⟨245, true, (184823/500000)⟩⟩, ⟨.polynomial 72, [89, 86, 24], ⟨247, true, (70891/200000)⟩⟩, ⟨.polynomial 73, [58, 0, 77], ⟨279, false, (428763/1000000)⟩⟩]
def state23 : List Endpoint := [⟨279, false, (428763/1000000)⟩, ⟨247, true, (70891/200000)⟩, ⟨245, true, (184823/500000)⟩, ⟨239, true, (362313/1000000)⟩, ⟨237, true, (314281/1000000)⟩, ⟨58, true, (418233/1000000)⟩, ⟨56, true, (353127/1000000)⟩, ⟨38, true, (38431/125000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 74, [89, 15, 77], ⟨125, true, (394303/1000000)⟩⟩, ⟨.polynomial 75, [91, 88, 26], ⟨258, true, (48739/125000)⟩⟩, ⟨.polynomial 76, [91, 18, 76], ⟨259, true, (177741/500000)⟩⟩, ⟨.polynomial 77, [91, 90, 24], ⟨278, true, (46449/125000)⟩⟩, ⟨.polynomial 78, [31, 40, 78], ⟨359, true, (370231/1000000)⟩⟩, ⟨.polynomial 79, [84, 83, 29], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 81, [83, 81, 18], ⟨156, true, (36737/100000)⟩⟩, ⟨.polynomial 6, [18, 103, 15, 36, 73], ⟨15, true, (131399/1000000)⟩⟩]
def state24 : List Endpoint := [⟨15, true, (131399/1000000)⟩, ⟨156, true, (36737/100000)⟩, ⟨149, true, (38431/125000)⟩, ⟨359, true, (370231/1000000)⟩, ⟨278, true, (46449/125000)⟩, ⟨259, true, (177741/500000)⟩, ⟨258, true, (48739/125000)⟩, ⟨125, true, (394303/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 7, [43, 51, 109, 18, 68], ⟨29, true, (121887/1000000)⟩⟩, ⟨.polynomial 9, [102, 19, 12, 53, 67], ⟨234, true, (65199/500000)⟩⟩, ⟨.polynomial 10, [102, 100, 101, 9, 71], ⟨126, true, (29357/250000)⟩⟩, ⟨.polynomial 11, [102, 8, 21, 101, 72], ⟨269, true, (73069/500000)⟩⟩, ⟨.polynomial 12, [23, 97, 19, 98, 81], ⟨358, true, (6501/50000)⟩⟩, ⟨.polynomial 97, [24, 26, 111, 40, 60], ⟨356, true, (8561/50000)⟩⟩, ⟨.polynomial 15, [4, 45, 24, 99, 71], ⟨248, true, (134033/1000000)⟩⟩, ⟨.polynomial 18, [26, 104, 112, 47, 86], ⟨357, true, (145539/1000000)⟩⟩]
def state25 : List Endpoint := [⟨357, true, (145539/1000000)⟩, ⟨248, true, (134033/1000000)⟩, ⟨356, true, (8561/50000)⟩, ⟨358, true, (6501/50000)⟩, ⟨269, true, (73069/500000)⟩, ⟨126, true, (29357/250000)⟩, ⟨234, true, (65199/500000)⟩, ⟨29, true, (121887/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 19, [27, 92, 8, 11, 72], ⟨59, true, (133489/1000000)⟩⟩, ⟨.polynomial 21, [115, 10, 23, 101, 50], ⟨16, true, (151063/1000000)⟩⟩, ⟨.polynomial 98, [32, 107, 115, 22, 27], ⟨27, true, (89803/500000)⟩⟩, ⟨.polynomial 99, [23, 97, 20, 55, 19], ⟨347, true, (177621/1000000)⟩⟩, ⟨.polynomial 84, [21, 93, 16, 98, 20], ⟨478, true, (157481/1000000)⟩⟩, ⟨.polynomial 23, [12, 15, 117, 31, 85], ⟨129, true, (125521/1000000)⟩⟩, ⟨.polynomial 85, [32, 42, 10, 100, 67], ⟨279, true, (34279/200000)⟩⟩, ⟨.polynomial 28, [17, 123, 1, 65, 33, 5, 83], ⟨69, true, (177569/1000000)⟩⟩]
def state26 : List Endpoint := [⟨69, true, (177569/1000000)⟩, ⟨279, true, (34279/200000)⟩, ⟨129, true, (125521/1000000)⟩, ⟨478, true, (157481/1000000)⟩, ⟨347, true, (177621/1000000)⟩, ⟨27, true, (89803/500000)⟩, ⟨16, true, (151063/1000000)⟩, ⟨59, true, (133489/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 29, [9, 0, 55, 124, 34, 119, 82], ⟨46, true, (69513/500000)⟩⟩, ⟨.polynomial 100, [17, 53, 55, 123, 30, 109, 58], ⟨18, true, (2579/12500)⟩⟩, ⟨.polynomial 37, [20, 120, 4, 66, 36, 110, 86], ⟨369, true, (16437/125000)⟩⟩, ⟨.polynomial 38, [12, 0, 58, 121, 37, 55, 85], ⟨346, true, (3891/25000)⟩⟩, ⟨.polynomial 41, [39, 107, 20, 8, 36, 110, 84], ⟨47, true, (69409/500000)⟩⟩, ⟨.polynomial 87, [118, 60, 25, 109, 27, 107, 88], ⟨578, true, (57669/500000)⟩⟩, ⟨.polynomial 43, [17, 12, 35, 114, 37, 23, 98], ⟨168, true, (2459/12500)⟩⟩, ⟨.polynomial 101, [42, 69, 23, 54, 39, 1, 87], ⟨78, true, (225471/1000000)⟩⟩]
def state27 : List Endpoint := [⟨78, true, (225471/1000000)⟩, ⟨168, true, (2459/12500)⟩, ⟨578, true, (57669/500000)⟩, ⟨47, true, (69409/500000)⟩, ⟨346, true, (3891/25000)⟩, ⟨369, true, (16437/125000)⟩, ⟨18, true, (2579/12500)⟩, ⟨46, true, (69513/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨78, true, (225471/1000000)⟩, ⟨168, true, (2459/12500)⟩, ⟨578, true, (57669/500000)⟩, ⟨47, true, (69409/500000)⟩, ⟨346, true, (3891/25000)⟩, ⟨369, true, (16437/125000)⟩, ⟨18, true, (2579/12500)⟩, ⟨46, true, (69513/500000)⟩, ⟨279, true, (34279/200000)⟩, ⟨129, true, (125521/1000000)⟩, ⟨478, true, (157481/1000000)⟩, ⟨27, true, (89803/500000)⟩, ⟨16, true, (151063/1000000)⟩, ⟨59, true, (133489/1000000)⟩, ⟨357, true, (145539/1000000)⟩, ⟨248, true, (134033/1000000)⟩, ⟨356, true, (8561/50000)⟩, ⟨358, true, (6501/50000)⟩, ⟨269, true, (73069/500000)⟩, ⟨126, true, (29357/250000)⟩, ⟨15, true, (131399/1000000)⟩, ⟨156, true, (36737/100000)⟩, ⟨149, true, (38431/125000)⟩, ⟨278, true, (46449/125000)⟩, ⟨247, true, (70891/200000)⟩, ⟨245, true, (184823/500000)⟩, ⟨56, true, (353127/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨13, true, (322089/1000000)⟩, ⟨249, true, (29151/40000)⟩, ⟨35, true, (728131/1000000)⟩, ⟨367, true, (128281/1000000)⟩, ⟨67, true, (167127/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨34, true, (375289/1000000)⟩, ⟨379, true, (132399/1000000)⟩, ⟨79, true, (74249/500000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨379, false, (75279/200000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨158, false, (392337031/488281250)⟩, ⟨489, false, (167428879619/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨135, false, (27241/31250)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (4009/31250)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 28, 33, 34, 38, 39, 40, 42, 43, 45, 50, 56, 66, 68, 69, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 45, [84, 65, 22, 23, 9, 10, 51], ⟨178, true, (40713/200000)⟩⟩, ⟨.polynomial 90, [35, 66, 78, 37, 28, 71, 42], ⟨48, true, (102691/500000)⟩⟩, ⟨.polynomial 46, [32, 35, 22, 37, 30, 68, 50], ⟨79, true, (38941/250000)⟩⟩, ⟨.polynomial 47, [33, 68, 20, 0, 30, 69, 58], ⟨379, true, (8413/62500)⟩⟩, ⟨.polynomial 48, [96, 11, 87], ⟨24, true, (162513/500000)⟩⟩, ⟨.polynomial 49, [16, 94, 86], ⟨25, true, (182803/500000)⟩⟩, ⟨.polynomial 91, [96, 13, 10], ⟨34, true, (193833/500000)⟩⟩, ⟨.polynomial 92, [67, 97, 33], ⟨356, false, (85117/200000)⟩⟩]
def state28 : List Endpoint := [⟨356, false, (85117/200000)⟩, ⟨34, true, (193833/500000)⟩, ⟨25, true, (182803/500000)⟩, ⟨24, true, (162513/500000)⟩, ⟨379, true, (8413/62500)⟩, ⟨79, true, (38941/250000)⟩, ⟨48, true, (102691/500000)⟩, ⟨178, true, (40713/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 50, [98, 20, 84], ⟨13, true, (337063/1000000)⟩⟩, ⟨.polynomial 102, [12, 98, 83], ⟨45, true, (162409/500000)⟩⟩, ⟨.polynomial 103, [13, 7, 80], ⟨49, true, (193791/500000)⟩⟩, ⟨.polynomial 53, [100, 11, 13], ⟨58, true, (433809/1000000)⟩⟩, ⟨.polynomial 54, [98, 94, 28], ⟨235, true, (17861/50000)⟩⟩, ⟨.polynomial 104, [99, 31, 18], ⟨239, true, (185317/500000)⟩⟩, ⟨.polynomial 57, [95, 22, 80], ⟨259, true, (71479/200000)⟩⟩, ⟨.polynomial 58, [34, 94, 16], ⟨128, true, (101787/250000)⟩⟩]
def state29 : List Endpoint := [⟨128, true, (101787/250000)⟩, ⟨259, true, (71479/200000)⟩, ⟨239, true, (185317/500000)⟩, ⟨235, true, (17861/50000)⟩, ⟨58, true, (433809/1000000)⟩, ⟨49, true, (193791/500000)⟩, ⟨45, true, (162409/500000)⟩, ⟨13, true, (337063/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 59, [30, 12, 82], ⟨359, true, (373147/1000000)⟩⟩, ⟨.polynomial 60, [27, 87, 82], ⟨489, true, (343481/1000000)⟩⟩, ⟨.polynomial 62, [87, 20, 17], ⟨158, true, (411903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [83, 102, 26, 111, 46, 104, 96], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [83, 101, 109, 31, 50, 7], ⟨357, true, (73143/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [84, 102, 110, 32, 11, 46], ⟨457, true, (93601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 101, 109, 114, 25, 46, 32], ⟨467, true, (179207/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [85, 102, 110, 115, 12, 52, 5], ⟨469, true, (417501/1000000)⟩⟩]
def state30 : List Endpoint := [⟨469, true, (417501/1000000)⟩, ⟨467, true, (179207/1000000)⟩, ⟨457, true, (93601/1000000)⟩, ⟨357, true, (73143/500000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨158, true, (411903/1000000)⟩, ⟨489, true, (343481/1000000)⟩, ⟨359, true, (373147/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [84, 40, 50, 114, 82, 7], ⟨369, false, (364899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [84, 101, 37, 115, 13, 42, 6], ⟨568, true, (3331/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [65, 57, 58, 116, 56, 5], ⟨356, true, (171437/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [84, 5, 116, 30, 115, 49, 95], ⟨179, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [68, 95, 60, 117, 55, 45, 8], ⟨378, true, (153079/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [83, 105, 48, 115, 54, 107, 104], ⟨456, true, (183961/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [84, 106, 49, 116, 53, 1, 29], ⟨678, true, (47819/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [85, 107, 50, 117, 39, 27, 3], ⟨679, true, (16401/125000)⟩⟩]
def state31 : List Endpoint := [⟨679, true, (16401/125000)⟩, ⟨678, true, (47819/250000)⟩, ⟨456, true, (183961/1000000)⟩, ⟨378, true, (153079/1000000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨356, true, (171437/1000000)⟩, ⟨568, true, (3331/15625)⟩, ⟨369, false, (364899/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [85, 2, 114, 115, 27, 26], ⟨26, true, (18617/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [86, 3, 115, 116, 62, 18], ⟨269, true, (36599/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [72, 11, 114, 117, 43, 56, 6], ⟨169, true, (151893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [86, 11, 1, 118, 60, 107], ⟨456, true, (93/500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [87, 106, 44, 60, 22, 85], ⟨379, false, (90727/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [84, 106, 108, 15, 44, 63, 49], ⟨67, true, (22061/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [85, 107, 109, 16, 36, 26, 44], ⟨78, true, (243367/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [76, 7, 109, 16, 68, 5], ⟨279, true, (34817/200000)⟩⟩]
def state32 : List Endpoint := [⟨279, true, (34817/200000)⟩, ⟨78, true, (243367/1000000)⟩, ⟨67, true, (22061/125000)⟩, ⟨379, false, (90727/250000)⟩, ⟨456, true, (93/500)⟩, ⟨169, true, (151893/1000000)⟩, ⟨269, true, (36599/250000)⟩, ⟨26, true, (18617/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨279, true, (34817/200000)⟩, ⟨78, true, (243367/1000000)⟩, ⟨67, true, (22061/125000)⟩, ⟨379, false, (90727/250000)⟩, ⟨456, true, (93/500)⟩, ⟨169, true, (151893/1000000)⟩, ⟨269, true, (36599/250000)⟩, ⟨26, true, (18617/200000)⟩, ⟨679, true, (16401/125000)⟩, ⟨678, true, (47819/250000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨356, true, (171437/1000000)⟩, ⟨568, true, (3331/15625)⟩, ⟨369, false, (364899/1000000)⟩, ⟨469, true, (417501/1000000)⟩, ⟨467, true, (179207/1000000)⟩, ⟨457, true, (93601/1000000)⟩, ⟨357, true, (73143/500000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨158, true, (411903/1000000)⟩, ⟨489, true, (343481/1000000)⟩, ⟨128, true, (101787/250000)⟩, ⟨49, true, (193791/500000)⟩, ⟨13, true, (337063/1000000)⟩, ⟨356, false, (85117/200000)⟩, ⟨34, true, (193833/500000)⟩, ⟨25, true, (182803/500000)⟩, ⟨379, true, (8413/62500)⟩, ⟨79, true, (38941/250000)⟩, ⟨178, true, (40713/200000)⟩, ⟨168, true, (2459/12500)⟩, ⟨578, true, (57669/500000)⟩, ⟨47, true, (69409/500000)⟩, ⟨346, true, (3891/25000)⟩, ⟨369, true, (16437/125000)⟩, ⟨46, true, (69513/500000)⟩, ⟨129, true, (125521/1000000)⟩, ⟨478, true, (157481/1000000)⟩, ⟨59, true, (133489/1000000)⟩, ⟨248, true, (134033/1000000)⟩, ⟨156, true, (36737/100000)⟩, ⟨38, true, (38431/125000)⟩, ⟨35, true, (728131/1000000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨158, false, (392337031/488281250)⟩, ⟨489, false, (167428879619/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨135, false, (27241/31250)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (4009/31250)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 29, 31, 32, 33, 34, 36, 37, 39, 41, 42, 43, 44, 45, 47, 49, 50, 53, 55, 61, 67, 70, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [51, 70, 75, 37, 87, 21, 36], ⟨127, true, (213429/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [51, 30, 32, 75, 27, 96, 95], ⟨27, true, (183591/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [52, 31, 33, 76, 44, 25, 43], ⟨37, true, (418277/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [52, 73, 74, 34, 14, 21, 37], ⟨367, true, (32621/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [53, 74, 75, 35, 44, 34, 9], ⟨167, true, (37651/200000)⟩⟩, ⟨.polynomial 0, [1, 77], ⟨35, true, (365167/500000)⟩⟩, ⟨.polynomial 1, [89, 14], ⟨249, true, (365529/500000)⟩⟩, ⟨.polynomial 105, [14, 42, 93], ⟨24, true, (325111/1000000)⟩⟩]
def state33 : List Endpoint := [⟨24, true, (325111/1000000)⟩, ⟨249, true, (365529/500000)⟩, ⟨35, true, (365167/500000)⟩, ⟨167, true, (37651/200000)⟩, ⟨367, true, (32621/250000)⟩, ⟨37, true, (418277/1000000)⟩, ⟨27, true, (183591/1000000)⟩, ⟨127, true, (213429/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 2, [6, 100, 92], ⟨25, true, (369591/1000000)⟩⟩, ⟨.polynomial 94, [74, 6, 101], ⟨357, false, (72087/200000)⟩⟩, ⟨.polynomial 68, [103, 100, 28], ⟨38, true, (307903/1000000)⟩⟩, ⟨.polynomial 106, [43, 103, 27], ⟨45, true, (325419/1000000)⟩⟩, ⟨.polynomial 70, [104, 14, 84], ⟨56, true, (45311/125000)⟩⟩, ⟨.polynomial 95, [105, 14, 44], ⟨58, true, (90341/200000)⟩⟩, ⟨.polynomial 107, [103, 99, 25], ⟨235, true, (357437/1000000)⟩⟩, ⟨.polynomial 96, [104, 98, 11], ⟨237, true, (79121/250000)⟩⟩]
def state34 : List Endpoint := [⟨237, true, (79121/250000)⟩, ⟨235, true, (357437/1000000)⟩, ⟨58, true, (90341/200000)⟩, ⟨56, true, (45311/125000)⟩, ⟨45, true, (325419/1000000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨357, false, (72087/200000)⟩, ⟨25, true, (369591/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 71, [105, 22, 50], ⟨239, true, (92723/250000)⟩⟩, ⟨.polynomial 4, [103, 102, 21], ⟨245, true, (93/250)⟩⟩, ⟨.polynomial 72, [104, 101, 33], ⟨247, true, (365207/1000000)⟩⟩, ⟨.polynomial 73, [75, 0, 94], ⟨279, false, (418011/1000000)⟩⟩, ⟨.polynomial 74, [104, 19, 94], ⟨125, true, (399429/1000000)⟩⟩, ⟨.polynomial 75, [106, 103, 33], ⟨258, true, (24949/62500)⟩⟩, ⟨.polynomial 76, [106, 22, 93], ⟨259, true, (72017/200000)⟩⟩, ⟨.polynomial 77, [106, 105, 32], ⟨278, true, (94319/250000)⟩⟩]
def state35 : List Endpoint := [⟨278, true, (94319/250000)⟩, ⟨259, true, (72017/200000)⟩, ⟨258, true, (24949/62500)⟩, ⟨125, true, (399429/1000000)⟩, ⟨279, false, (418011/1000000)⟩, ⟨247, true, (365207/1000000)⟩, ⟨245, true, (93/250)⟩, ⟨239, true, (92723/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 78, [41, 51, 95], ⟨359, true, (186947/500000)⟩⟩, ⟨.polynomial 79, [101, 100, 35], ⟨149, true, (307903/1000000)⟩⟩, ⟨.polynomial 81, [100, 98, 21], ⟨156, true, (74851/200000)⟩⟩, ⟨.polynomial 6, [21, 118, 50, 65, 90], ⟨15, true, (68107/500000)⟩⟩, ⟨.polynomial 108, [20, 113, 19, 114, 86], ⟨26, true, (93633/1000000)⟩⟩, ⟨.polynomial 7, [21, 65, 124, 22, 86], ⟨29, true, (62157/500000)⟩⟩, ⟨.polynomial 9, [118, 23, 13, 69, 85], ⟨234, true, (134327/1000000)⟩⟩, ⟨.polynomial 11, [117, 8, 24, 116, 89], ⟨269, true, (147067/1000000)⟩⟩]
def state36 : List Endpoint := [⟨269, true, (147067/1000000)⟩, ⟨234, true, (134327/1000000)⟩, ⟨29, true, (62157/500000)⟩, ⟨26, true, (93633/1000000)⟩, ⟨15, true, (68107/500000)⟩, ⟨156, true, (74851/200000)⟩, ⟨149, true, (307903/1000000)⟩, ⟨359, true, (186947/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 12, [26, 112, 21, 113, 98], ⟨358, true, (6517/50000)⟩⟩, ⟨.polynomial 97, [27, 29, 126, 50, 78], ⟨356, true, (174467/1000000)⟩⟩, ⟨.polynomial 15, [3, 54, 27, 114, 88], ⟨248, true, (34709/250000)⟩⟩, ⟨.polynomial 109, [17, 49, 121, 112, 91], ⟨456, true, (187121/1000000)⟩⟩, ⟨.polynomial 18, [30, 120, 128, 21, 104], ⟨357, true, (36653/250000)⟩⟩, ⟨.polynomial 110, [25, 121, 129, 19, 105], ⟨457, true, (93999/1000000)⟩⟩, ⟨.polynomial 19, [32, 111, 10, 13, 91], ⟨59, true, (136341/1000000)⟩⟩, ⟨.polynomial 21, [132, 12, 26, 118, 63], ⟨16, true, (32199/200000)⟩⟩]
def state37 : List Endpoint := [⟨16, true, (32199/200000)⟩, ⟨59, true, (136341/1000000)⟩, ⟨457, true, (93999/1000000)⟩, ⟨357, true, (36653/250000)⟩, ⟨456, true, (187121/1000000)⟩, ⟨248, true, (34709/250000)⟩, ⟨356, true, (174467/1000000)⟩, ⟨358, true, (6517/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨16, true, (32199/200000)⟩, ⟨59, true, (136341/1000000)⟩, ⟨457, true, (93999/1000000)⟩, ⟨357, true, (36653/250000)⟩, ⟨456, true, (187121/1000000)⟩, ⟨248, true, (34709/250000)⟩, ⟨356, true, (174467/1000000)⟩, ⟨358, true, (6517/50000)⟩, ⟨269, true, (147067/1000000)⟩, ⟨29, true, (62157/500000)⟩, ⟨26, true, (93633/1000000)⟩, ⟨15, true, (68107/500000)⟩, ⟨156, true, (74851/200000)⟩, ⟨149, true, (307903/1000000)⟩, ⟨278, true, (94319/250000)⟩, ⟨258, true, (24949/62500)⟩, ⟨125, true, (399429/1000000)⟩, ⟨279, false, (418011/1000000)⟩, ⟨247, true, (365207/1000000)⟩, ⟨237, true, (79121/250000)⟩, ⟨58, true, (90341/200000)⟩, ⟨56, true, (45311/125000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨357, false, (72087/200000)⟩, ⟨249, true, (365529/500000)⟩, ⟨35, true, (365167/500000)⟩, ⟨367, true, (32621/250000)⟩, ⟨37, true, (418277/1000000)⟩, ⟨78, true, (243367/1000000)⟩, ⟨67, true, (22061/125000)⟩, ⟨379, false, (90727/250000)⟩, ⟨679, true, (16401/125000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨369, false, (364899/1000000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨158, true, (411903/1000000)⟩, ⟨489, true, (343481/1000000)⟩, ⟨128, true, (101787/250000)⟩, ⟨49, true, (193791/500000)⟩, ⟨13, true, (337063/1000000)⟩, ⟨356, false, (85117/200000)⟩, ⟨34, true, (193833/500000)⟩, ⟨379, true, (8413/62500)⟩, ⟨79, true, (38941/250000)⟩, ⟨346, true, (3891/25000)⟩, ⟨46, true, (69513/500000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨158, false, (392337031/488281250)⟩, ⟨489, false, (167428879619/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨135, false, (27241/31250)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (4009/31250)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 24, 26, 27, 29, 30, 33, 34, 36, 37, 41, 42, 43, 48, 50, 53, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 73, 75, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135, 136] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 98, [27, 87, 95, 19, 23], ⟨27, true, (11849/62500)⟩⟩, ⟨.polynomial 99, [20, 79, 19, 43, 18], ⟨347, true, (11751/62500)⟩⟩, ⟨.polynomial 84, [20, 75, 16, 80, 19], ⟨478, true, (165189/1000000)⟩⟩, ⟨.polynomial 23, [12, 16, 97, 27, 67], ⟨129, true, (31683/250000)⟩⟩, ⟨.polynomial 85, [28, 35, 12, 82, 50], ⟨279, true, (174661/1000000)⟩⟩, ⟨.polynomial 111, [21, 101, 17, 103, 93, 44, 73], ⟨126, true, (118501/1000000)⟩⟩, ⟨.polynomial 28, [19, 16, 2, 51, 30, 6, 66], ⟨69, true, (93779/500000)⟩⟩, ⟨.polynomial 29, [12, 0, 43, 17, 31, 100, 65], ⟨46, true, (28803/200000)⟩⟩]
def state38 : List Endpoint := [⟨46, true, (28803/200000)⟩, ⟨69, true, (93779/500000)⟩, ⟨126, true, (118501/1000000)⟩, ⟨279, true, (174661/1000000)⟩, ⟨129, true, (31683/250000)⟩, ⟨478, true, (165189/1000000)⟩, ⟨347, true, (11751/62500)⟩, ⟨27, true, (11849/62500)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 112, [21, 104, 102, 52, 46, 90, 41], ⟨14, true, (108461/500000)⟩⟩, ⟨.polynomial 100, [20, 43, 44, 105, 29, 91, 49], ⟨18, true, (113867/500000)⟩⟩, ⟨.polynomial 37, [23, 102, 6, 54, 34, 92, 70], ⟨369, true, (132943/1000000)⟩⟩, ⟨.polynomial 38, [16, 0, 47, 103, 35, 45, 69], ⟨346, true, (39807/250000)⟩⟩, ⟨.polynomial 41, [37, 91, 23, 10, 51, 14, 68], ⟨47, true, (71821/500000)⟩⟩, ⟨.polynomial 113, [38, 10, 20, 0, 35, 15, 76], ⟨347, true, (194367/1000000)⟩⟩, ⟨.polynomial 87, [101, 50, 28, 94, 29, 92, 73], ⟨578, true, (29717/250000)⟩⟩, ⟨.polynomial 43, [22, 15, 35, 97, 37, 27, 83], ⟨168, true, (25557/125000)⟩⟩]
def state39 : List Endpoint := [⟨168, true, (25557/125000)⟩, ⟨578, true, (29717/250000)⟩, ⟨347, true, (194367/1000000)⟩, ⟨47, true, (71821/500000)⟩, ⟨346, true, (39807/250000)⟩, ⟨369, true, (132943/1000000)⟩, ⟨18, true, (113867/500000)⟩, ⟨14, true, (108461/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 45, [106, 89, 29, 30, 12, 13, 75], ⟨178, true, (12943/62500)⟩⟩, ⟨.polynomial 90, [58, 90, 100, 60, 39, 95, 47], ⟨48, true, (43633/200000)⟩⟩, ⟨.polynomial 46, [43, 50, 29, 60, 57, 92, 74], ⟨79, true, (79563/500000)⟩⟩, ⟨.polynomial 47, [44, 92, 26, 0, 41, 93, 82], ⟨379, true, (135457/1000000)⟩⟩, ⟨.polynomial 114, [110, 93, 57, 98, 25, 52, 37], ⟨148, true, (118591/500000)⟩⟩, ⟨.polynomial 48, [31, 13, 110], ⟨24, true, (41331/125000)⟩⟩, ⟨.polynomial 49, [21, 117, 109], ⟨25, true, (11737/31250)⟩⟩, ⟨.polynomial 91, [119, 15, 11], ⟨34, true, (396243/1000000)⟩⟩]
def state40 : List Endpoint := [⟨34, true, (396243/1000000)⟩, ⟨25, true, (11737/31250)⟩, ⟨24, true, (41331/125000)⟩, ⟨148, true, (118591/500000)⟩, ⟨379, true, (135457/1000000)⟩, ⟨79, true, (79563/500000)⟩, ⟨48, true, (43633/200000)⟩, ⟨178, true, (12943/62500)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 92, [92, 120, 45], ⟨356, false, (13007/31250)⟩⟩, ⟨.polynomial 50, [121, 25, 107], ⟨13, true, (69399/200000)⟩⟩, ⟨.polynomial 102, [13, 121, 28], ⟨45, true, (330641/1000000)⟩⟩, ⟨.polynomial 103, [14, 8, 105], ⟨49, true, (49471/125000)⟩⟩, ⟨.polynomial 53, [123, 56, 13], ⟨58, true, (91047/200000)⟩⟩, ⟨.polynomial 54, [121, 117, 35], ⟨235, true, (360467/1000000)⟩⟩, ⟨.polynomial 104, [122, 38, 19], ⟨239, true, (37301/100000)⟩⟩, ⟨.polynomial 55, [120, 119, 35], ⟨245, true, (373121/1000000)⟩⟩]
def state41 : List Endpoint := [⟨245, true, (373121/1000000)⟩, ⟨239, true, (37301/100000)⟩, ⟨235, true, (360467/1000000)⟩, ⟨58, true, (91047/200000)⟩, ⟨49, true, (49471/125000)⟩, ⟨45, true, (330641/1000000)⟩, ⟨13, true, (69399/200000)⟩, ⟨356, false, (13007/31250)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 57, [119, 27, 106], ⟨259, true, (360661/1000000)⟩⟩, ⟨.polynomial 58, [27, 118, 17], ⟨128, true, (415957/1000000)⟩⟩, ⟨.polynomial 59, [37, 14, 108], ⟨359, true, (375069/1000000)⟩⟩, ⟨.polynomial 60, [32, 113, 108], ⟨489, true, (351189/1000000)⟩⟩, ⟨.polynomial 62, [113, 21, 19], ⟨158, true, (104739/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [109, 126, 29, 47, 59, 128, 120], ⟨368, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [109, 125, 133, 37, 63, 8], ⟨357, true, (147021/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [110, 126, 134, 38, 12, 7], ⟨457, true, (47427/500000)⟩⟩]
def state42 : List Endpoint := [⟨457, true, (47427/500000)⟩, ⟨357, true, (147021/1000000)⟩, ⟨368, true, (24393/200000)⟩, ⟨158, true, (104739/250000)⟩, ⟨489, true, (351189/1000000)⟩, ⟨359, true, (375069/1000000)⟩, ⟨128, true, (415957/1000000)⟩, ⟨259, true, (360661/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨457, true, (47427/500000)⟩, ⟨357, true, (147021/1000000)⟩, ⟨368, true, (24393/200000)⟩, ⟨158, true, (104739/250000)⟩, ⟨489, true, (351189/1000000)⟩, ⟨359, true, (375069/1000000)⟩, ⟨128, true, (415957/1000000)⟩, ⟨259, true, (360661/1000000)⟩, ⟨245, true, (373121/1000000)⟩, ⟨239, true, (37301/100000)⟩, ⟨58, true, (91047/200000)⟩, ⟨49, true, (49471/125000)⟩, ⟨13, true, (69399/200000)⟩, ⟨356, false, (13007/31250)⟩, ⟨34, true, (396243/1000000)⟩, ⟨25, true, (11737/31250)⟩, ⟨24, true, (41331/125000)⟩, ⟨148, true, (118591/500000)⟩, ⟨379, true, (135457/1000000)⟩, ⟨79, true, (79563/500000)⟩, ⟨48, true, (43633/200000)⟩, ⟨178, true, (12943/62500)⟩, ⟨168, true, (25557/125000)⟩, ⟨578, true, (29717/250000)⟩, ⟨347, true, (194367/1000000)⟩, ⟨47, true, (71821/500000)⟩, ⟨346, true, (39807/250000)⟩, ⟨369, true, (132943/1000000)⟩, ⟨18, true, (113867/500000)⟩, ⟨14, true, (108461/500000)⟩, ⟨46, true, (28803/200000)⟩, ⟨126, true, (118501/1000000)⟩, ⟨279, true, (174661/1000000)⟩, ⟨129, true, (31683/250000)⟩, ⟨478, true, (165189/1000000)⟩, ⟨16, true, (32199/200000)⟩, ⟨59, true, (136341/1000000)⟩, ⟨456, true, (187121/1000000)⟩, ⟨248, true, (34709/250000)⟩, ⟨356, true, (174467/1000000)⟩, ⟨358, true, (6517/50000)⟩, ⟨26, true, (93633/1000000)⟩, ⟨156, true, (74851/200000)⟩, ⟨149, true, (307903/1000000)⟩, ⟨278, true, (94319/250000)⟩, ⟨247, true, (365207/1000000)⟩, ⟨56, true, (45311/125000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨249, true, (365529/500000)⟩, ⟨35, true, (365167/500000)⟩, ⟨367, true, (32621/250000)⟩, ⟨37, true, (418277/1000000)⟩, ⟨67, true, (22061/125000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨158, false, (392337031/488281250)⟩, ⟨489, false, (167428879619/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨135, false, (27241/31250)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (4009/31250)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 40, 41, 44, 45, 46, 47, 50, 52, 53, 54, 58, 61, 62, 64, 65, 66, 67, 69, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [77, 92, 100, 41, 29, 97, 17], ⟨146, true, (265261/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [78, 93, 101, 42, 26, 46, 35], ⟨467, true, (7423/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [79, 94, 102, 43, 13, 50, 6], ⟨469, true, (424357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [78, 42, 49, 106, 76, 8], ⟨369, false, (22237/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [79, 5, 106, 55, 109, 19], ⟨27, true, (190139/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [79, 94, 40, 108, 15, 45, 8], ⟨568, true, (217457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [61, 56, 58, 109, 55, 7], ⟨356, true, (10911/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [79, 7, 109, 32, 108, 50, 90], ⟨179, true, (24393/200000)⟩⟩]
def state43 : List Endpoint := [⟨179, true, (24393/200000)⟩, ⟨356, true, (10911/62500)⟩, ⟨568, true, (217457/1000000)⟩, ⟨27, true, (190139/1000000)⟩, ⟨369, false, (22237/62500)⟩, ⟨469, true, (424357/1000000)⟩, ⟨467, true, (7423/40000)⟩, ⟨146, true, (265261/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [64, 90, 60, 110, 55, 48, 10], ⟨378, true, (76703/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [78, 98, 40, 108, 53, 0, 30], ⟨678, true, (96409/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 99, 41, 109, 42, 28, 2], ⟨679, true, (8243/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [79, 48, 106, 107, 27, 26], ⟨26, true, (95187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [80, 49, 107, 108, 60, 19], ⟨269, true, (18393/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [67, 11, 106, 109, 46, 56, 5], ⟨169, true, (38103/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [80, 11, 1, 110, 80], ⟨269, false, (358861/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [81, 12, 2, 111, 23, 102], ⟨456, true, (7623/40000)⟩⟩]
def state44 : List Endpoint := [⟨456, true, (7623/40000)⟩, ⟨269, false, (358861/1000000)⟩, ⟨169, true, (38103/250000)⟩, ⟨269, true, (18393/125000)⟩, ⟨26, true, (95187/1000000)⟩, ⟨679, true, (8243/62500)⟩, ⟨678, true, (96409/500000)⟩, ⟨378, true, (76703/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [82, 101, 48, 61, 25, 80], ⟨379, false, (44071/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [79, 101, 103, 17, 47, 63, 52], ⟨67, true, (183063/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [80, 102, 104, 18, 38, 28, 46], ⟨78, true, (259041/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [72, 8, 104, 17, 67, 6], ⟨279, true, (35093/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [81, 100, 105, 54, 117, 26, 53], ⟨127, true, (107763/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [81, 42, 44, 105, 70, 33, 68], ⟨37, true, (422559/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [81, 102, 103, 45, 15, 24, 49], ⟨367, true, (65637/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [82, 103, 104, 46, 65, 45, 9], ⟨167, true, (11917/62500)⟩⟩]
def state45 : List Endpoint := [⟨167, true, (11917/62500)⟩, ⟨367, true, (65637/500000)⟩, ⟨37, true, (422559/1000000)⟩, ⟨127, true, (107763/500000)⟩, ⟨279, true, (35093/200000)⟩, ⟨78, true, (259041/1000000)⟩, ⟨67, true, (183063/1000000)⟩, ⟨379, false, (44071/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨167, true, (11917/62500)⟩, ⟨367, true, (65637/500000)⟩, ⟨37, true, (422559/1000000)⟩, ⟨127, true, (107763/500000)⟩, ⟨279, true, (35093/200000)⟩, ⟨78, true, (259041/1000000)⟩, ⟨67, true, (183063/1000000)⟩, ⟨379, false, (44071/125000)⟩, ⟨456, true, (7623/40000)⟩, ⟨269, false, (358861/1000000)⟩, ⟨269, true, (18393/125000)⟩, ⟨26, true, (95187/1000000)⟩, ⟨679, true, (8243/62500)⟩, ⟨678, true, (96409/500000)⟩, ⟨179, true, (24393/200000)⟩, ⟨356, true, (10911/62500)⟩, ⟨568, true, (217457/1000000)⟩, ⟨27, true, (190139/1000000)⟩, ⟨369, false, (22237/62500)⟩, ⟨469, true, (424357/1000000)⟩, ⟨467, true, (7423/40000)⟩, ⟨146, true, (265261/1000000)⟩, ⟨457, true, (47427/500000)⟩, ⟨357, true, (147021/1000000)⟩, ⟨368, true, (24393/200000)⟩, ⟨158, true, (104739/250000)⟩, ⟨489, true, (351189/1000000)⟩, ⟨128, true, (415957/1000000)⟩, ⟨49, true, (49471/125000)⟩, ⟨13, true, (69399/200000)⟩, ⟨356, false, (13007/31250)⟩, ⟨34, true, (396243/1000000)⟩, ⟨379, true, (135457/1000000)⟩, ⟨79, true, (79563/500000)⟩, ⟨578, true, (29717/250000)⟩, ⟨347, true, (194367/1000000)⟩, ⟨47, true, (71821/500000)⟩, ⟨346, true, (39807/250000)⟩, ⟨369, true, (132943/1000000)⟩, ⟨46, true, (28803/200000)⟩, ⟨129, true, (31683/250000)⟩, ⟨59, true, (136341/1000000)⟩, ⟨248, true, (34709/250000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨158, false, (392337031/488281250)⟩, ⟨489, false, (167428879619/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨135, false, (27241/31250)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (4009/31250)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 35, 36, 37, 38, 42, 43, 47, 48, 49, 50, 51, 54, 57, 60, 62, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 0, [1, 72], ⟨35, true, (182781/250000)⟩⟩, ⟨.polynomial 1, [84, 13], ⟨249, true, (365869/500000)⟩⟩, ⟨.polynomial 105, [13, 41, 88], ⟨24, true, (166101/500000)⟩⟩, ⟨.polynomial 2, [20, 95, 87], ⟨25, true, (376139/1000000)⟩⟩, ⟨.polynomial 94, [69, 6, 96], ⟨357, false, (356153/1000000)⟩⟩, ⟨.polynomial 68, [98, 95, 29], ⟨38, true, (61593/200000)⟩⟩, ⟨.polynomial 106, [42, 98, 28], ⟨45, true, (41437/125000)⟩⟩, ⟨.polynomial 70, [99, 13, 79], ⟨56, true, (369063/1000000)⟩⟩]
def state46 : List Endpoint := [⟨56, true, (369063/1000000)⟩, ⟨45, true, (41437/125000)⟩, ⟨38, true, (61593/200000)⟩, ⟨357, false, (356153/1000000)⟩, ⟨25, true, (376139/1000000)⟩, ⟨24, true, (166101/500000)⟩, ⟨249, true, (365869/500000)⟩, ⟨35, true, (182781/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 95, [100, 13, 42], ⟨58, true, (470909/1000000)⟩⟩, ⟨.polynomial 107, [98, 94, 24], ⟨235, true, (5634/15625)⟩⟩, ⟨.polynomial 96, [99, 93, 11], ⟨237, true, (158637/500000)⟩⟩, ⟨.polynomial 71, [100, 21, 49], ⟨239, true, (373087/1000000)⟩⟩, ⟨.polynomial 4, [98, 97, 20], ⟨245, true, (15063/40000)⟩⟩, ⟨.polynomial 72, [99, 96, 33], ⟨247, true, (14863/40000)⟩⟩, ⟨.polynomial 73, [70, 0, 89], ⟨279, false, (411643/1000000)⟩⟩, ⟨.polynomial 74, [99, 18, 89], ⟨125, true, (200763/500000)⟩⟩]
def state47 : List Endpoint := [⟨125, true, (200763/500000)⟩, ⟨279, false, (411643/1000000)⟩, ⟨247, true, (14863/40000)⟩, ⟨245, true, (15063/40000)⟩, ⟨239, true, (373087/1000000)⟩, ⟨237, true, (158637/500000)⟩, ⟨235, true, (5634/15625)⟩, ⟨58, true, (470909/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 75, [101, 98, 32], ⟨258, true, (403457/1000000)⟩⟩, ⟨.polynomial 76, [101, 21, 88], ⟨259, true, (72293/200000)⟩⟩, ⟨.polynomial 77, [101, 100, 31], ⟨278, true, (189409/500000)⟩⟩, ⟨.polynomial 78, [42, 51, 90], ⟨359, true, (187739/500000)⟩⟩, ⟨.polynomial 79, [96, 95, 34], ⟨149, true, (61593/200000)⟩⟩, ⟨.polynomial 81, [95, 93, 21], ⟨156, true, (11771/31250)⟩⟩, ⟨.polynomial 82, [94, 93, 34], ⟨569, true, (4967/15625)⟩⟩, ⟨.polynomial 6, [22, 114, 52, 64, 86], ⟨15, true, (17387/125000)⟩⟩]
def state48 : List Endpoint := [⟨15, true, (17387/125000)⟩, ⟨569, true, (4967/15625)⟩, ⟨156, true, (11771/31250)⟩, ⟨149, true, (61593/200000)⟩, ⟨359, true, (187739/500000)⟩, ⟨278, true, (189409/500000)⟩, ⟨259, true, (72293/200000)⟩, ⟨258, true, (403457/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 108, [21, 109, 20, 110, 82], ⟨26, true, (5967/62500)⟩⟩, ⟨.polynomial 7, [22, 65, 119, 23, 82], ⟨29, true, (125863/1000000)⟩⟩, ⟨.polynomial 9, [114, 24, 14, 68, 81], ⟨234, true, (6839/50000)⟩⟩, ⟨.polynomial 11, [113, 9, 25, 112, 85], ⟨269, true, (9209/62500)⟩⟩, ⟨.polynomial 12, [27, 108, 22, 109, 94], ⟨358, true, (65219/500000)⟩⟩, ⟨.polynomial 97, [28, 30, 122, 52, 74], ⟨356, true, (175667/1000000)⟩⟩, ⟨.polynomial 15, [3, 56, 28, 110, 84], ⟨248, true, (7061/50000)⟩⟩, ⟨.polynomial 18, [30, 115, 123, 21, 99], ⟨357, true, (73571/500000)⟩⟩]
def state49 : List Endpoint := [⟨357, true, (73571/500000)⟩, ⟨248, true, (7061/50000)⟩, ⟨356, true, (175667/1000000)⟩, ⟨358, true, (65219/500000)⟩, ⟨269, true, (9209/62500)⟩, ⟨234, true, (6839/50000)⟩, ⟨29, true, (125863/1000000)⟩, ⟨26, true, (5967/62500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 110, [25, 116, 124, 19, 100], ⟨457, true, (19087/200000)⟩⟩, ⟨.polynomial 115, [32, 111, 26, 4, 93], ⟨345, true, (16057/125000)⟩⟩, ⟨.polynomial 19, [33, 107, 10, 14, 87], ⟨59, true, (68957/500000)⟩⟩, ⟨.polynomial 21, [128, 13, 27, 114, 65], ⟨16, true, (1333/8000)⟩⟩, ⟨.polynomial 116, [122, 13, 121, 55, 45], ⟨456, true, (38471/200000)⟩⟩, ⟨.polynomial 98, [39, 121, 129, 26, 32], ⟨27, true, (193187/1000000)⟩⟩, ⟨.polynomial 84, [24, 108, 19, 113, 23], ⟨478, true, (169531/1000000)⟩⟩, ⟨.polynomial 23, [13, 18, 130, 37, 100], ⟨129, true, (25477/200000)⟩⟩]
def state50 : List Endpoint := [⟨129, true, (25477/200000)⟩, ⟨478, true, (169531/1000000)⟩, ⟨27, true, (193187/1000000)⟩, ⟨456, true, (38471/200000)⟩, ⟨16, true, (1333/8000)⟩, ⟨59, true, (68957/500000)⟩, ⟨345, true, (16057/125000)⟩, ⟨457, true, (19087/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨129, true, (25477/200000)⟩, ⟨478, true, (169531/1000000)⟩, ⟨27, true, (193187/1000000)⟩, ⟨456, true, (38471/200000)⟩, ⟨16, true, (1333/8000)⟩, ⟨59, true, (68957/500000)⟩, ⟨345, true, (16057/125000)⟩, ⟨457, true, (19087/200000)⟩, ⟨357, true, (73571/500000)⟩, ⟨248, true, (7061/50000)⟩, ⟨356, true, (175667/1000000)⟩, ⟨358, true, (65219/500000)⟩, ⟨269, true, (9209/62500)⟩, ⟨26, true, (5967/62500)⟩, ⟨15, true, (17387/125000)⟩, ⟨156, true, (11771/31250)⟩, ⟨149, true, (61593/200000)⟩, ⟨278, true, (189409/500000)⟩, ⟨258, true, (403457/1000000)⟩, ⟨125, true, (200763/500000)⟩, ⟨279, false, (411643/1000000)⟩, ⟨247, true, (14863/40000)⟩, ⟨58, true, (470909/1000000)⟩, ⟨56, true, (369063/1000000)⟩, ⟨38, true, (61593/200000)⟩, ⟨249, true, (365869/500000)⟩, ⟨35, true, (182781/250000)⟩, ⟨367, true, (65637/500000)⟩, ⟨37, true, (422559/1000000)⟩, ⟨78, true, (259041/1000000)⟩, ⟨67, true, (183063/1000000)⟩, ⟨379, false, (44071/125000)⟩, ⟨679, true, (8243/62500)⟩, ⟨179, true, (24393/200000)⟩, ⟨369, false, (22237/62500)⟩, ⟨146, true, (265261/1000000)⟩, ⟨368, true, (24393/200000)⟩, ⟨158, true, (104739/250000)⟩, ⟨489, true, (351189/1000000)⟩, ⟨128, true, (415957/1000000)⟩, ⟨49, true, (49471/125000)⟩, ⟨13, true, (69399/200000)⟩, ⟨356, false, (13007/31250)⟩, ⟨34, true, (396243/1000000)⟩, ⟨379, true, (135457/1000000)⟩, ⟨79, true, (79563/500000)⟩, ⟨347, true, (194367/1000000)⟩, ⟨346, true, (39807/250000)⟩, ⟨46, true, (28803/200000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨158, false, (392337031/488281250)⟩, ⟨489, false, (167428879619/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨135, false, (27241/31250)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (476941040889/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 21, 23, 24, 25, 26, 31, 32, 34, 38, 39, 41, 42, 45, 46, 47, 52, 54, 58, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 79, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 85, [25, 32, 12, 81, 49], ⟨279, true, (87819/500000)⟩⟩, ⟨.polynomial 111, [20, 99, 16, 101, 91, 42, 72], ⟨126, true, (120043/1000000)⟩⟩, ⟨.polynomial 28, [18, 15, 2, 50, 27, 6, 65], ⟨69, true, (96937/500000)⟩⟩, ⟨.polynomial 29, [12, 0, 41, 16, 28, 98, 64], ⟨46, true, (147177/1000000)⟩⟩, ⟨.polynomial 112, [20, 102, 100, 51, 44, 89, 38], ⟨14, true, (7049/31250)⟩⟩, ⟨.polynomial 100, [19, 41, 42, 103, 27, 90, 47], ⟨18, true, (59897/250000)⟩⟩, ⟨.polynomial 37, [22, 100, 6, 53, 31, 91, 69], ⟨369, true, (6683/50000)⟩⟩, ⟨.polynomial 38, [16, 0, 45, 101, 32, 43, 68], ⟨346, true, (16067/100000)⟩⟩]
def state51 : List Endpoint := [⟨346, true, (16067/100000)⟩, ⟨369, true, (6683/50000)⟩, ⟨18, true, (59897/250000)⟩, ⟨14, true, (7049/31250)⟩, ⟨46, true, (147177/1000000)⟩, ⟨69, true, (96937/500000)⟩, ⟨126, true, (120043/1000000)⟩, ⟨279, true, (87819/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 41, [34, 90, 22, 54, 49, 15, 67], ⟨47, true, (36751/250000)⟩⟩, ⟨.polynomial 113, [35, 10, 20, 0, 33, 16, 75], ⟨347, true, (24903/125000)⟩⟩, ⟨.polynomial 87, [99, 48, 27, 93, 28, 91, 72], ⟨578, true, (120303/1000000)⟩⟩, ⟨.polynomial 43, [22, 15, 33, 96, 35, 26, 82], ⟨168, true, (104123/500000)⟩⟩, ⟨.polynomial 45, [104, 88, 28, 29, 12, 13, 74], ⟨178, true, (208411/1000000)⟩⟩, ⟨.polynomial 90, [56, 89, 99, 58, 37, 94, 44], ⟨48, true, (227729/1000000)⟩⟩, ⟨.polynomial 46, [40, 47, 28, 58, 55, 91, 73], ⟨79, true, (5029/31250)⟩⟩, ⟨.polynomial 47, [41, 91, 26, 0, 39, 92, 81], ⟨379, true, (67919/500000)⟩⟩]
def state52 : List Endpoint := [⟨379, true, (67919/500000)⟩, ⟨79, true, (5029/31250)⟩, ⟨48, true, (227729/1000000)⟩, ⟨178, true, (208411/1000000)⟩, ⟨168, true, (104123/500000)⟩, ⟨578, true, (120303/1000000)⟩, ⟨347, true, (24903/125000)⟩, ⟨47, true, (36751/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 114, [108, 92, 55, 97, 25, 49, 36], ⟨148, true, (15223/62500)⟩⟩, ⟨.polynomial 48, [30, 13, 108], ⟨24, true, (335649/1000000)⟩⟩, ⟨.polynomial 49, [20, 115, 107], ⟨25, true, (379187/1000000)⟩⟩, ⟨.polynomial 91, [117, 15, 11], ⟨34, true, (400847/1000000)⟩⟩, ⟨.polynomial 92, [91, 118, 43], ⟨356, false, (409649/1000000)⟩⟩, ⟨.polynomial 50, [119, 25, 106], ⟨13, true, (2821/8000)⟩⟩, ⟨.polynomial 102, [13, 119, 29], ⟨45, true, (335439/1000000)⟩⟩, ⟨.polynomial 103, [14, 8, 104], ⟨49, true, (100233/250000)⟩⟩]
def state53 : List Endpoint := [⟨49, true, (100233/250000)⟩, ⟨45, true, (335439/1000000)⟩, ⟨13, true, (2821/8000)⟩, ⟨356, false, (409649/1000000)⟩, ⟨34, true, (400847/1000000)⟩, ⟨25, true, (379187/1000000)⟩, ⟨24, true, (335649/1000000)⟩, ⟨148, true, (15223/62500)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 53, [121, 53, 13], ⟨58, true, (59043/125000)⟩⟩, ⟨.polynomial 54, [119, 115, 35], ⟨235, true, (361667/1000000)⟩⟩, ⟨.polynomial 104, [120, 38, 19], ⟨239, true, (93501/250000)⟩⟩, ⟨.polynomial 55, [118, 117, 30], ⟨245, true, (75671/200000)⟩⟩, ⟨.polynomial 117, [119, 26, 63], ⟨124, true, (14947/31250)⟩⟩, ⟨.polynomial 57, [118, 28, 106], ⟨259, true, (180819/500000)⟩⟩, ⟨.polynomial 58, [28, 117, 18], ⟨128, true, (421289/1000000)⟩⟩, ⟨.polynomial 59, [39, 15, 108], ⟨359, true, (18799/50000)⟩⟩]
def state54 : List Endpoint := [⟨359, true, (18799/50000)⟩, ⟨128, true, (421289/1000000)⟩, ⟨259, true, (180819/500000)⟩, ⟨124, true, (14947/31250)⟩, ⟨245, true, (75671/200000)⟩, ⟨239, true, (93501/250000)⟩, ⟨235, true, (361667/1000000)⟩, ⟨58, true, (59043/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 60, [33, 113, 108], ⟨489, true, (355531/1000000)⟩⟩, ⟨.polynomial 62, [113, 22, 20], ⟨158, true, (210857/500000)⟩⟩, ⟨.polynomial 118, [40], ⟨135, false, (108943/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [110, 126, 31, 48, 59, 128, 121], ⟨368, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [110, 125, 133, 38, 62, 10], ⟨357, true, (147289/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [111, 126, 134, 39, 14, 9], ⟨457, true, (96207/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [111, 125, 133, 51, 33, 9, 21], ⟨146, true, (272321/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [112, 126, 134, 52, 30, 60, 40], ⟨467, true, (94851/500000)⟩⟩]
def state55 : List Endpoint := [⟨467, true, (94851/500000)⟩, ⟨146, true, (272321/1000000)⟩, ⟨457, true, (96207/1000000)⟩, ⟨357, true, (147289/1000000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (108943/125000)⟩, ⟨158, true, (210857/500000)⟩, ⟨489, true, (355531/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨467, true, (94851/500000)⟩, ⟨146, true, (272321/1000000)⟩, ⟨457, true, (96207/1000000)⟩, ⟨357, true, (147289/1000000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (108943/125000)⟩, ⟨158, true, (210857/500000)⟩, ⟨489, true, (355531/1000000)⟩, ⟨359, true, (18799/50000)⟩, ⟨128, true, (421289/1000000)⟩, ⟨259, true, (180819/500000)⟩, ⟨124, true, (14947/31250)⟩, ⟨245, true, (75671/200000)⟩, ⟨239, true, (93501/250000)⟩, ⟨58, true, (59043/125000)⟩, ⟨49, true, (100233/250000)⟩, ⟨13, true, (2821/8000)⟩, ⟨356, false, (409649/1000000)⟩, ⟨34, true, (400847/1000000)⟩, ⟨25, true, (379187/1000000)⟩, ⟨24, true, (335649/1000000)⟩, ⟨379, true, (67919/500000)⟩, ⟨79, true, (5029/31250)⟩, ⟨48, true, (227729/1000000)⟩, ⟨178, true, (208411/1000000)⟩, ⟨168, true, (104123/500000)⟩, ⟨578, true, (120303/1000000)⟩, ⟨347, true, (24903/125000)⟩, ⟨47, true, (36751/250000)⟩, ⟨346, true, (16067/100000)⟩, ⟨369, true, (6683/50000)⟩, ⟨18, true, (59897/250000)⟩, ⟨46, true, (147177/1000000)⟩, ⟨126, true, (120043/1000000)⟩, ⟨279, true, (87819/500000)⟩, ⟨129, true, (25477/200000)⟩, ⟨478, true, (169531/1000000)⟩, ⟨456, true, (38471/200000)⟩, ⟨16, true, (1333/8000)⟩, ⟨59, true, (68957/500000)⟩, ⟨345, true, (16057/125000)⟩, ⟨248, true, (7061/50000)⟩, ⟨356, true, (175667/1000000)⟩, ⟨358, true, (65219/500000)⟩, ⟨26, true, (5967/62500)⟩, ⟨156, true, (11771/31250)⟩, ⟨149, true, (61593/200000)⟩, ⟨278, true, (189409/500000)⟩, ⟨247, true, (14863/40000)⟩, ⟨56, true, (369063/1000000)⟩, ⟨38, true, (61593/200000)⟩, ⟨249, true, (365869/500000)⟩, ⟨35, true, (182781/250000)⟩, ⟨367, true, (65637/500000)⟩, ⟨37, true, (422559/1000000)⟩, ⟨67, true, (183063/1000000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨158, false, (392337031/488281250)⟩, ⟨489, false, (167428879619/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 38, 39, 40, 41, 43, 44, 45, 46, 49, 50, 51, 53, 55, 56, 57, 61, 63, 64, 65, 66, 67, 68, 70, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139, 140] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [79, 93, 100, 44, 15, 51, 7], ⟨469, true, (428209/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [78, 43, 50, 104, 76, 9], ⟨369, false, (174721/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [79, 5, 104, 56, 107, 21], ⟨27, true, (193731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [79, 94, 41, 106, 17, 46, 9], ⟨568, true, (220349/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [62, 57, 59, 107, 56, 7], ⟨356, true, (175707/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [79, 7, 107, 33, 106, 51, 90], ⟨179, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [65, 90, 61, 108, 56, 49, 10], ⟨378, true, (76771/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [78, 98, 40, 106, 54, 0, 31], ⟨678, true, (96661/500000)⟩⟩]
def state56 : List Endpoint := [⟨678, true, (96661/500000)⟩, ⟨378, true, (76771/500000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨356, true, (175707/1000000)⟩, ⟨568, true, (220349/1000000)⟩, ⟨27, true, (193731/1000000)⟩, ⟨369, false, (174721/500000)⟩, ⟨469, true, (428209/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 99, 41, 107, 42, 29, 2], ⟨679, true, (66067/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [79, 46, 105, 106, 29, 28], ⟨26, true, (96347/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [80, 47, 106, 107, 61, 20], ⟨269, true, (18421/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [68, 11, 105, 108, 46, 57, 5], ⟨169, true, (76333/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [80, 11, 1, 109, 24, 101], ⟨456, true, (194773/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [81, 100, 47, 61, 26, 79], ⟨379, false, (346489/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [79, 100, 102, 16, 46, 63, 52], ⟨67, true, (93627/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [80, 101, 103, 17, 38, 29, 46], ⟨78, true, (27027/100000)⟩⟩]
def state57 : List Endpoint := [⟨78, true, (27027/100000)⟩, ⟨67, true, (93627/500000)⟩, ⟨379, false, (346489/1000000)⟩, ⟨456, true, (194773/1000000)⟩, ⟨169, true, (76333/500000)⟩, ⟨269, true, (18421/125000)⟩, ⟨26, true, (96347/1000000)⟩, ⟨679, true, (66067/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [72, 7, 103, 16, 67, 5], ⟨279, true, (21991/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [81, 99, 104, 53, 28, 26, 52], ⟨127, true, (6779/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [81, 42, 44, 104, 70, 34, 68], ⟨37, true, (424409/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [81, 101, 102, 45, 14, 23, 49], ⟨367, true, (131591/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [82, 102, 103, 46, 65, 45, 8], ⟨167, true, (95861/500000)⟩⟩, ⟨.polynomial 0, [1, 105], ⟨35, true, (731441/1000000)⟩⟩, ⟨.polynomial 1, [116, 13], ⟨249, true, (45749/62500)⟩⟩, ⟨.polynomial 105, [13, 55, 120], ⟨24, true, (84131/250000)⟩⟩]
def state58 : List Endpoint := [⟨24, true, (84131/250000)⟩, ⟨249, true, (45749/62500)⟩, ⟨35, true, (731441/1000000)⟩, ⟨167, true, (95861/500000)⟩, ⟨367, true, (131591/1000000)⟩, ⟨37, true, (424409/1000000)⟩, ⟨127, true, (6779/31250)⟩, ⟨279, true, (21991/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨24, true, (84131/250000)⟩, ⟨249, true, (45749/62500)⟩, ⟨35, true, (731441/1000000)⟩, ⟨167, true, (95861/500000)⟩, ⟨367, true, (131591/1000000)⟩, ⟨37, true, (424409/1000000)⟩, ⟨127, true, (6779/31250)⟩, ⟨279, true, (21991/125000)⟩, ⟨78, true, (27027/100000)⟩, ⟨67, true, (93627/500000)⟩, ⟨379, false, (346489/1000000)⟩, ⟨456, true, (194773/1000000)⟩, ⟨269, true, (18421/125000)⟩, ⟨679, true, (66067/500000)⟩, ⟨678, true, (96661/500000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨356, true, (175707/1000000)⟩, ⟨568, true, (220349/1000000)⟩, ⟨27, true, (193731/1000000)⟩, ⟨369, false, (174721/500000)⟩, ⟨469, true, (428209/1000000)⟩, ⟨467, true, (94851/500000)⟩, ⟨146, true, (272321/1000000)⟩, ⟨457, true, (96207/1000000)⟩, ⟨357, true, (147289/1000000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (108943/125000)⟩, ⟨158, true, (210857/500000)⟩, ⟨489, true, (355531/1000000)⟩, ⟨128, true, (421289/1000000)⟩, ⟨49, true, (100233/250000)⟩, ⟨13, true, (2821/8000)⟩, ⟨356, false, (409649/1000000)⟩, ⟨34, true, (400847/1000000)⟩, ⟨379, true, (67919/500000)⟩, ⟨79, true, (5029/31250)⟩, ⟨578, true, (120303/1000000)⟩, ⟨347, true, (24903/125000)⟩, ⟨47, true, (36751/250000)⟩, ⟨346, true, (16067/100000)⟩, ⟨369, true, (6683/50000)⟩, ⟨46, true, (147177/1000000)⟩, ⟨126, true, (120043/1000000)⟩, ⟨129, true, (25477/200000)⟩, ⟨59, true, (68957/500000)⟩, ⟨345, true, (16057/125000)⟩, ⟨248, true, (7061/50000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨489, false, (167428879619/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 39, 40, 41, 42, 45, 46, 50, 51, 52, 53, 54, 56, 57, 59, 63, 64, 65, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 2, [18, 92, 85], ⟨25, true, (379731/1000000)⟩⟩, ⟨.polynomial 68, [94, 91, 26], ⟨38, true, (307973/1000000)⟩⟩, ⟨.polynomial 106, [40, 94, 25], ⟨45, true, (336211/1000000)⟩⟩, ⟨.polynomial 70, [95, 12, 77], ⟨56, true, (186627/500000)⟩⟩, ⟨.polynomial 95, [96, 12, 40], ⟨58, true, (483573/1000000)⟩⟩, ⟨.polynomial 107, [94, 91, 21], ⟨235, true, (361707/1000000)⟩⟩, ⟨.polynomial 71, [95, 18, 46], ⟨239, true, (93507/250000)⟩⟩, ⟨.polynomial 4, [94, 93, 18], ⟨245, true, (380773/1000000)⟩⟩]
def state59 : List Endpoint := [⟨245, true, (380773/1000000)⟩, ⟨239, true, (93507/250000)⟩, ⟨235, true, (361707/1000000)⟩, ⟨58, true, (483573/1000000)⟩, ⟨56, true, (186627/500000)⟩, ⟨45, true, (336211/1000000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨25, true, (379731/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 119, [95, 50, 30], ⟨124, true, (121341/250000)⟩⟩, ⟨.polynomial 72, [96, 93, 30], ⟨247, true, (187851/500000)⟩⟩, ⟨.polynomial 73, [68, 0, 87], ⟨279, false, (101879/250000)⟩⟩, ⟨.polynomial 74, [96, 17, 87], ⟨125, true, (25183/62500)⟩⟩, ⟨.polynomial 75, [98, 95, 29], ⟨258, true, (406349/1000000)⟩⟩, ⟨.polynomial 76, [98, 20, 86], ⟨259, true, (45241/125000)⟩⟩, ⟨.polynomial 77, [98, 97, 28], ⟨278, true, (189661/500000)⟩⟩, ⟨.polynomial 78, [39, 49, 88], ⟨359, true, (376127/1000000)⟩⟩]
def state60 : List Endpoint := [⟨359, true, (376127/1000000)⟩, ⟨278, true, (189661/500000)⟩, ⟨259, true, (45241/125000)⟩, ⟨258, true, (406349/1000000)⟩, ⟨125, true, (25183/62500)⟩, ⟨279, false, (101879/250000)⟩, ⟨247, true, (187851/500000)⟩, ⟨124, true, (121341/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 79, [94, 93, 31], ⟨149, true, (307973/1000000)⟩⟩, ⟨.polynomial 81, [93, 91, 20], ⟨156, true, (188861/500000)⟩⟩, ⟨.polynomial 120, [113, 110, 17, 23, 85], ⟨27, true, (487/2500)⟩⟩, ⟨.polynomial 6, [21, 110, 50, 63, 84], ⟨15, true, (140727/1000000)⟩⟩, ⟨.polynomial 108, [20, 106, 19, 107, 80], ⟨26, true, (48269/500000)⟩⟩, ⟨.polynomial 7, [21, 64, 115, 22, 80], ⟨29, true, (63383/500000)⟩⟩, ⟨.polynomial 9, [110, 23, 15, 68, 79], ⟨234, true, (137973/1000000)⟩⟩, ⟨.polynomial 11, [110, 9, 24, 109, 83], ⟨269, true, (1843/12500)⟩⟩]
def state61 : List Endpoint := [⟨269, true, (1843/12500)⟩, ⟨234, true, (137973/1000000)⟩, ⟨29, true, (63383/500000)⟩, ⟨26, true, (48269/500000)⟩, ⟨15, true, (140727/1000000)⟩, ⟨27, true, (487/2500)⟩, ⟨156, true, (188861/500000)⟩, ⟨149, true, (307973/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 12, [26, 106, 22, 69, 92], ⟨358, true, (65269/500000)⟩⟩, ⟨.polynomial 97, [27, 29, 118, 49, 74], ⟨356, true, (35229/200000)⟩⟩, ⟨.polynomial 15, [3, 54, 27, 108, 82], ⟨248, true, (142487/1000000)⟩⟩, ⟨.polynomial 109, [19, 47, 114, 106, 85], ⟨456, true, (39191/200000)⟩⟩, ⟨.polynomial 18, [30, 113, 120, 22, 98], ⟨357, true, (147337/1000000)⟩⟩, ⟨.polynomial 110, [26, 114, 121, 21, 99], ⟨457, true, (24159/250000)⟩⟩, ⟨.polynomial 115, [32, 110, 27, 5, 92], ⟨345, true, (3231/25000)⟩⟩, ⟨.polynomial 19, [33, 106, 11, 15, 57], ⟨59, true, (69391/500000)⟩⟩]
def state62 : List Endpoint := [⟨59, true, (69391/500000)⟩, ⟨345, true, (3231/25000)⟩, ⟨457, true, (24159/250000)⟩, ⟨357, true, (147337/1000000)⟩, ⟨456, true, (39191/200000)⟩, ⟨248, true, (142487/1000000)⟩, ⟨356, true, (35229/200000)⟩, ⟨358, true, (65269/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 21, [125, 14, 28, 113, 64], ⟨16, true, (170489/1000000)⟩⟩, ⟨.polynomial 84, [23, 105, 18, 110, 22], ⟨478, true, (34461/200000)⟩⟩, ⟨.polynomial 23, [12, 17, 125, 35, 97], ⟨129, true, (25549/200000)⟩⟩, ⟨.polynomial 85, [36, 48, 11, 112, 82], ⟨279, true, (175991/1000000)⟩⟩, ⟨.polynomial 111, [24, 129, 18, 131, 122, 67, 103], ⟨126, true, (24181/200000)⟩⟩, ⟨.polynomial 28, [20, 16, 2, 78, 38, 4, 96], ⟨69, true, (198049/1000000)⟩⟩, ⟨.polynomial 29, [11, 0, 66, 17, 39, 128, 95], ⟨46, true, (37267/250000)⟩⟩, ⟨.polynomial 112, [22, 132, 130, 78, 69, 120, 58], ⟨14, true, (231427/1000000)⟩⟩]
def state63 : List Endpoint := [⟨14, true, (231427/1000000)⟩, ⟨46, true, (37267/250000)⟩, ⟨69, true, (198049/1000000)⟩, ⟨126, true, (24181/200000)⟩, ⟨279, true, (175991/1000000)⟩, ⟨129, true, (25549/200000)⟩, ⟨478, true, (34461/200000)⟩, ⟨16, true, (170489/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨14, true, (231427/1000000)⟩, ⟨46, true, (37267/250000)⟩, ⟨126, true, (24181/200000)⟩, ⟨279, true, (175991/1000000)⟩, ⟨129, true, (25549/200000)⟩, ⟨478, true, (34461/200000)⟩, ⟨16, true, (170489/1000000)⟩, ⟨59, true, (69391/500000)⟩, ⟨345, true, (3231/25000)⟩, ⟨457, true, (24159/250000)⟩, ⟨357, true, (147337/1000000)⟩, ⟨456, true, (39191/200000)⟩, ⟨248, true, (142487/1000000)⟩, ⟨356, true, (35229/200000)⟩, ⟨358, true, (65269/500000)⟩, ⟨269, true, (1843/12500)⟩, ⟨26, true, (48269/500000)⟩, ⟨15, true, (140727/1000000)⟩, ⟨27, true, (487/2500)⟩, ⟨156, true, (188861/500000)⟩, ⟨149, true, (307973/1000000)⟩, ⟨278, true, (189661/500000)⟩, ⟨258, true, (406349/1000000)⟩, ⟨279, false, (101879/250000)⟩, ⟨247, true, (187851/500000)⟩, ⟨124, true, (121341/250000)⟩, ⟨58, true, (483573/1000000)⟩, ⟨56, true, (186627/500000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨249, true, (45749/62500)⟩, ⟨35, true, (731441/1000000)⟩, ⟨367, true, (131591/1000000)⟩, ⟨37, true, (424409/1000000)⟩, ⟨78, true, (27027/100000)⟩, ⟨67, true, (93627/500000)⟩, ⟨379, false, (346489/1000000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨146, true, (272321/1000000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (108943/125000)⟩, ⟨158, true, (210857/500000)⟩, ⟨489, true, (355531/1000000)⟩, ⟨128, true, (421289/1000000)⟩, ⟨13, true, (2821/8000)⟩, ⟨356, false, (409649/1000000)⟩, ⟨34, true, (400847/1000000)⟩, ⟨379, true, (67919/500000)⟩, ⟨79, true, (5029/31250)⟩, ⟨347, true, (24903/125000)⟩, ⟨346, true, (16067/100000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨489, false, (167428879619/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 25, 27, 29, 30, 31, 35, 36, 38, 41, 42, 44, 45, 48, 49, 50, 55, 62, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 77, 79, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 100, [17, 38, 40, 96, 26, 84, 44], ⟨18, true, (247423/1000000)⟩⟩, ⟨.polynomial 37, [21, 93, 5, 50, 30, 85, 63], ⟨369, true, (133963/1000000)⟩⟩, ⟨.polynomial 38, [14, 0, 43, 94, 31, 40, 62], ⟨346, true, (80707/500000)⟩⟩, ⟨.polynomial 41, [33, 84, 20, 51, 46, 12, 42], ⟨47, true, (149317/1000000)⟩⟩, ⟨.polynomial 113, [34, 9, 18, 0, 32, 13, 69], ⟨347, true, (202423/1000000)⟩⟩, ⟨.polynomial 87, [93, 46, 26, 87, 27, 85, 66], ⟨578, true, (30281/250000)⟩⟩, ⟨.polynomial 43, [20, 12, 32, 90, 34, 25, 76], ⟨168, true, (210569/1000000)⟩⟩, ⟨.polynomial 45, [32, 82, 27, 28, 11, 12, 68], ⟨178, true, (5249/25000)⟩⟩]
def state64 : List Endpoint := [⟨178, true, (5249/25000)⟩, ⟨168, true, (210569/1000000)⟩, ⟨578, true, (30281/250000)⟩, ⟨347, true, (202423/1000000)⟩, ⟨47, true, (149317/1000000)⟩, ⟨346, true, (80707/500000)⟩, ⟨369, true, (133963/1000000)⟩, ⟨18, true, (247423/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 90, [53, 83, 93, 55, 36, 88, 43], ⟨48, true, (116723/500000)⟩⟩, ⟨.polynomial 46, [39, 45, 26, 55, 52, 85, 48], ⟨79, true, (80963/500000)⟩⟩, ⟨.polynomial 47, [40, 85, 24, 0, 38, 86, 75], ⟨379, true, (68021/500000)⟩⟩, ⟨.polynomial 114, [36, 86, 53, 91, 23, 47, 34], ⟨148, true, (62389/250000)⟩⟩, ⟨.polynomial 48, [28, 13, 102], ⟨24, true, (169303/500000)⟩⟩, ⟨.polynomial 49, [31, 108, 101], ⟨25, true, (238/625)⟩⟩, ⟨.polynomial 91, [110, 15, 11], ⟨34, true, (201741/500000)⟩⟩, ⟨.polynomial 92, [85, 111, 42], ⟨356, false, (202729/500000)⟩⟩]
def state65 : List Endpoint := [⟨356, false, (202729/500000)⟩, ⟨34, true, (201741/500000)⟩, ⟨25, true, (238/625)⟩, ⟨24, true, (169303/500000)⟩, ⟨148, true, (62389/250000)⟩, ⟨379, true, (68021/500000)⟩, ⟨79, true, (80963/500000)⟩, ⟨48, true, (116723/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 50, [112, 22, 100], ⟨13, true, (356489/1000000)⟩⟩, ⟨.polynomial 102, [13, 112, 26], ⟨45, true, (338953/1000000)⟩⟩, ⟨.polynomial 103, [14, 8, 98], ⟨49, true, (404243/1000000)⟩⟩, ⟨.polynomial 53, [114, 52, 13], ⟨58, true, (242197/500000)⟩⟩, ⟨.polynomial 54, [112, 109, 33], ⟨235, true, (72429/200000)⟩⟩, ⟨.polynomial 104, [113, 36, 19], ⟨239, true, (374403/1000000)⟩⟩, ⟨.polynomial 55, [112, 111, 33], ⟨245, true, (76391/200000)⟩⟩, ⟨.polynomial 117, [113, 25, 60], ⟨124, true, (243113/500000)⟩⟩]
def state66 : List Endpoint := [⟨124, true, (243113/500000)⟩, ⟨245, true, (76391/200000)⟩, ⟨239, true, (374403/1000000)⟩, ⟨235, true, (72429/200000)⟩, ⟨58, true, (242197/500000)⟩, ⟨49, true, (404243/1000000)⟩, ⟨45, true, (338953/1000000)⟩, ⟨13, true, (356489/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 57, [112, 27, 100], ⟨259, true, (361991/1000000)⟩⟩, ⟨.polynomial 58, [27, 111, 18], ⟨128, true, (212237/500000)⟩⟩, ⟨.polynomial 59, [36, 15, 102], ⟨359, true, (376379/1000000)⟩⟩, ⟨.polynomial 60, [32, 107, 102], ⟨489, true, (71661/200000)⟩⟩, ⟨.polynomial 62, [107, 22, 20], ⟨158, true, (106021/250000)⟩⟩, ⟨.polynomial 118, [37], ⟨135, false, (21769/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [104, 120, 31, 46, 58, 121, 115], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [104, 119, 126, 49, 61, 10], ⟨357, true, (36849/250000)⟩⟩]
def state67 : List Endpoint := [⟨357, true, (36849/250000)⟩, ⟨368, true, (60987/500000)⟩, ⟨135, false, (21769/25000)⟩, ⟨158, true, (106021/250000)⟩, ⟨489, true, (71661/200000)⟩, ⟨359, true, (376379/1000000)⟩, ⟨128, true, (212237/500000)⟩, ⟨259, true, (361991/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [105, 120, 127, 50, 14, 9], ⟨457, true, (19433/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [105, 119, 126, 49, 33, 9, 21], ⟨146, true, (139297/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [106, 120, 127, 50, 30, 58, 39], ⟨467, true, (38491/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [107, 121, 128, 51, 16, 64, 7], ⟨469, true, (5383/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [106, 49, 63, 132, 104, 9], ⟨369, false, (172707/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [107, 5, 132, 69, 135, 23], ⟨27, true, (195321/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [107, 122, 44, 134, 18, 52, 9], ⟨568, true, (55617/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [91, 70, 73, 135, 69, 7], ⟨356, true, (176161/1000000)⟩⟩]
def state68 : List Endpoint := [⟨356, true, (176161/1000000)⟩, ⟨568, true, (55617/250000)⟩, ⟨27, true, (195321/1000000)⟩, ⟨369, false, (172707/500000)⟩, ⟨469, true, (5383/12500)⟩, ⟨467, true, (38491/200000)⟩, ⟨146, true, (139297/500000)⟩, ⟨457, true, (19433/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨356, true, (176161/1000000)⟩, ⟨568, true, (55617/250000)⟩, ⟨27, true, (195321/1000000)⟩, ⟨369, false, (172707/500000)⟩, ⟨469, true, (5383/12500)⟩, ⟨467, true, (38491/200000)⟩, ⟨146, true, (139297/500000)⟩, ⟨457, true, (19433/200000)⟩, ⟨357, true, (36849/250000)⟩, ⟨368, true, (60987/500000)⟩, ⟨135, false, (21769/25000)⟩, ⟨158, true, (106021/250000)⟩, ⟨489, true, (71661/200000)⟩, ⟨128, true, (212237/500000)⟩, ⟨259, true, (361991/1000000)⟩, ⟨124, true, (243113/500000)⟩, ⟨245, true, (76391/200000)⟩, ⟨239, true, (374403/1000000)⟩, ⟨58, true, (242197/500000)⟩, ⟨49, true, (404243/1000000)⟩, ⟨13, true, (356489/1000000)⟩, ⟨356, false, (202729/500000)⟩, ⟨34, true, (201741/500000)⟩, ⟨25, true, (238/625)⟩, ⟨24, true, (169303/500000)⟩, ⟨379, true, (68021/500000)⟩, ⟨79, true, (80963/500000)⟩, ⟨48, true, (116723/500000)⟩, ⟨178, true, (5249/25000)⟩, ⟨168, true, (210569/1000000)⟩, ⟨578, true, (30281/250000)⟩, ⟨347, true, (202423/1000000)⟩, ⟨47, true, (149317/1000000)⟩, ⟨346, true, (80707/500000)⟩, ⟨369, true, (133963/1000000)⟩, ⟨18, true, (247423/1000000)⟩, ⟨46, true, (37267/250000)⟩, ⟨126, true, (24181/200000)⟩, ⟨279, true, (175991/1000000)⟩, ⟨129, true, (25549/200000)⟩, ⟨478, true, (34461/200000)⟩, ⟨16, true, (170489/1000000)⟩, ⟨59, true, (69391/500000)⟩, ⟨345, true, (3231/25000)⟩, ⟨456, true, (39191/200000)⟩, ⟨248, true, (142487/1000000)⟩, ⟨358, true, (65269/500000)⟩, ⟨156, true, (188861/500000)⟩, ⟨149, true, (307973/1000000)⟩, ⟨278, true, (189661/500000)⟩, ⟨247, true, (187851/500000)⟩, ⟨56, true, (186627/500000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨249, true, (45749/62500)⟩, ⟨35, true, (731441/1000000)⟩, ⟨67, true, (93627/500000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨489, false, (167428879619/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52, 54, 59, 60, 61, 64, 67, 68, 69, 70, 74, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [73, 7, 100, 32, 99, 48, 83], ⟨179, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [60, 83, 56, 101, 53, 47, 10], ⟨378, true, (76817/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [72, 91, 39, 99, 51, 0, 30], ⟨678, true, (193679/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [73, 92, 40, 100, 41, 28, 2], ⟨679, true, (132241/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [73, 48, 98, 99, 28, 27], ⟨26, true, (96963/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [74, 49, 99, 100, 58, 19], ⟨269, true, (18431/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [63, 11, 98, 101, 45, 54, 5], ⟨169, true, (152809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [74, 11, 1, 102, 23, 94], ⟨456, true, (24699/125000)⟩⟩]
def state69 : List Endpoint := [⟨456, true, (24699/125000)⟩, ⟨169, true, (152809/1000000)⟩, ⟨269, true, (18431/125000)⟩, ⟨26, true, (96963/1000000)⟩, ⟨679, true, (132241/1000000)⟩, ⟨678, true, (193679/1000000)⟩, ⟨378, true, (76817/500000)⟩, ⟨179, true, (60987/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [75, 93, 46, 58, 25, 73], ⟨379, false, (13703/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [73, 93, 95, 16, 31, 63, 29], ⟨37, true, (85273/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [74, 94, 96, 17, 46, 61, 51], ⟨67, true, (1899/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [75, 95, 97, 18, 38, 29, 46], ⟨78, true, (138711/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [68, 8, 97, 17, 65, 6], ⟨279, true, (176117/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [76, 93, 98, 53, 28, 26, 52], ⟨127, true, (21873/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [76, 94, 95, 44, 14, 23, 48], ⟨367, true, (32931/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [77, 95, 96, 45, 62, 44, 8], ⟨167, true, (24037/125000)⟩⟩]
def state70 : List Endpoint := [⟨167, true, (24037/125000)⟩, ⟨367, true, (32931/250000)⟩, ⟨127, true, (21873/100000)⟩, ⟨279, true, (176117/1000000)⟩, ⟨78, true, (138711/500000)⟩, ⟨67, true, (1899/10000)⟩, ⟨37, true, (85273/200000)⟩, ⟨379, false, (13703/40000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 0, [1, 98], ⟨35, true, (365787/500000)⟩⟩, ⟨.polynomial 1, [109, 13], ⟨249, true, (732091/1000000)⟩⟩, ⟨.polynomial 105, [13, 54, 113], ⟨24, true, (339031/1000000)⟩⟩, ⟨.polynomial 2, [21, 119, 112], ⟨25, true, (381321/1000000)⟩⟩, ⟨.polynomial 68, [121, 118, 29], ⟨38, true, (153987/500000)⟩⟩, ⟨.polynomial 106, [53, 121, 28], ⟨45, true, (169741/500000)⟩⟩, ⟨.polynomial 70, [122, 11, 104], ⟨56, true, (3759/10000)⟩⟩, ⟨.polynomial 95, [123, 11, 53], ⟨58, true, (245773/500000)⟩⟩]
def state71 : List Endpoint := [⟨58, true, (245773/500000)⟩, ⟨56, true, (3759/10000)⟩, ⟨45, true, (169741/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨25, true, (381321/1000000)⟩, ⟨24, true, (339031/1000000)⟩, ⟨249, true, (732091/1000000)⟩, ⟨35, true, (365787/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨58, true, (245773/500000)⟩, ⟨56, true, (3759/10000)⟩, ⟨45, true, (169741/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨25, true, (381321/1000000)⟩, ⟨24, true, (339031/1000000)⟩, ⟨249, true, (732091/1000000)⟩, ⟨35, true, (365787/500000)⟩, ⟨167, true, (24037/125000)⟩, ⟨367, true, (32931/250000)⟩, ⟨127, true, (21873/100000)⟩, ⟨279, true, (176117/1000000)⟩, ⟨78, true, (138711/500000)⟩, ⟨67, true, (1899/10000)⟩, ⟨37, true, (85273/200000)⟩, ⟨379, false, (13703/40000)⟩, ⟨456, true, (24699/125000)⟩, ⟨269, true, (18431/125000)⟩, ⟨679, true, (132241/1000000)⟩, ⟨678, true, (193679/1000000)⟩, ⟨179, true, (60987/500000)⟩, ⟨356, true, (176161/1000000)⟩, ⟨568, true, (55617/250000)⟩, ⟨369, false, (172707/500000)⟩, ⟨469, true, (5383/12500)⟩, ⟨467, true, (38491/200000)⟩, ⟨146, true, (139297/500000)⟩, ⟨357, true, (36849/250000)⟩, ⟨368, true, (60987/500000)⟩, ⟨135, false, (21769/25000)⟩, ⟨158, true, (106021/250000)⟩, ⟨489, true, (71661/200000)⟩, ⟨128, true, (212237/500000)⟩, ⟨49, true, (404243/1000000)⟩, ⟨13, true, (356489/1000000)⟩, ⟨356, false, (202729/500000)⟩, ⟨34, true, (201741/500000)⟩, ⟨379, true, (68021/500000)⟩, ⟨79, true, (80963/500000)⟩, ⟨347, true, (202423/1000000)⟩, ⟨346, true, (80707/500000)⟩, ⟨369, true, (133963/1000000)⟩, ⟨46, true, (37267/250000)⟩, ⟨126, true, (24181/200000)⟩, ⟨129, true, (25549/200000)⟩, ⟨59, true, (69391/500000)⟩, ⟨345, true, (3231/25000)⟩, ⟨248, true, (142487/1000000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23, 24, 25, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 43, 44, 45, 46, 49, 50, 55, 57, 58, 60, 61, 63, 66, 67, 69, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 107, [87, 84, 21], ⟨235, true, (362161/1000000)⟩⟩, ⟨.polynomial 71, [88, 18, 42], ⟨239, true, (374411/1000000)⟩⟩, ⟨.polynomial 4, [87, 86, 18], ⟨245, true, (47949/125000)⟩⟩, ⟨.polynomial 119, [88, 46, 29], ⟨124, true, (492499/1000000)⟩⟩, ⟨.polynomial 72, [89, 86, 29], ⟨247, true, (75691/200000)⟩⟩, ⟨.polynomial 73, [63, 0, 80], ⟨279, false, (404763/1000000)⟩⟩, ⟨.polynomial 74, [89, 16, 80], ⟨125, true, (40473/100000)⟩⟩, ⟨.polynomial 75, [91, 88, 29], ⟨258, true, (102117/250000)⟩⟩]
def state72 : List Endpoint := [⟨258, true, (102117/250000)⟩, ⟨125, true, (40473/100000)⟩, ⟨279, false, (404763/1000000)⟩, ⟨247, true, (75691/200000)⟩, ⟨124, true, (492499/1000000)⟩, ⟨245, true, (47949/125000)⟩, ⟨239, true, (374411/1000000)⟩, ⟨235, true, (362161/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 76, [91, 19, 79], ⟨259, true, (362117/1000000)⟩⟩, ⟨.polynomial 77, [91, 90, 28], ⟨278, true, (379679/1000000)⟩⟩, ⟨.polynomial 78, [37, 47, 81], ⟨359, true, (188219/500000)⟩⟩, ⟨.polynomial 79, [87, 86, 31], ⟨149, true, (153987/500000)⟩⟩, ⟨.polynomial 81, [86, 84, 20], ⟨156, true, (47287/125000)⟩⟩, ⟨.polynomial 120, [106, 103, 17, 27, 79], ⟨27, true, (19643/100000)⟩⟩, ⟨.polynomial 6, [21, 103, 48, 59, 78], ⟨15, true, (70879/500000)⟩⟩, ⟨.polynomial 108, [20, 99, 19, 100, 75], ⟨26, true, (9709/100000)⟩⟩]
def state73 : List Endpoint := [⟨26, true, (9709/100000)⟩, ⟨15, true, (70879/500000)⟩, ⟨27, true, (19643/100000)⟩, ⟨156, true, (47287/125000)⟩, ⟨149, true, (153987/500000)⟩, ⟨359, true, (188219/500000)⟩, ⟨278, true, (379679/1000000)⟩, ⟨259, true, (362117/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 7, [21, 60, 108, 22, 75], ⟨29, true, (63641/500000)⟩⟩, ⟨.polynomial 9, [103, 23, 15, 64, 74], ⟨234, true, (138587/1000000)⟩⟩, ⟨.polynomial 11, [103, 9, 24, 102, 78], ⟨269, true, (3687/25000)⟩⟩, ⟨.polynomial 12, [26, 99, 22, 65, 86], ⟨358, true, (65423/500000)⟩⟩, ⟨.polynomial 97, [27, 29, 111, 47, 70], ⟨356, true, (35269/200000)⟩⟩, ⟨.polynomial 15, [3, 52, 27, 101, 77], ⟨248, true, (2238/15625)⟩⟩, ⟨.polynomial 109, [19, 46, 107, 99, 80], ⟨456, true, (198397/1000000)⟩⟩, ⟨.polynomial 18, [30, 106, 113, 22, 92], ⟨357, true, (18427/125000)⟩⟩]
def state74 : List Endpoint := [⟨357, true, (18427/125000)⟩, ⟨456, true, (198397/1000000)⟩, ⟨248, true, (2238/15625)⟩, ⟨356, true, (35269/200000)⟩, ⟨358, true, (65423/500000)⟩, ⟨269, true, (3687/25000)⟩, ⟨234, true, (138587/1000000)⟩, ⟨29, true, (63641/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 110, [26, 107, 114, 21, 93], ⟨457, true, (97457/1000000)⟩⟩, ⟨.polynomial 115, [32, 103, 27, 5, 87], ⟨345, true, (32467/250000)⟩⟩, ⟨.polynomial 19, [33, 99, 11, 15, 55], ⟨59, true, (139417/1000000)⟩⟩, ⟨.polynomial 21, [118, 14, 28, 106, 62], ⟨16, true, (17299/100000)⟩⟩, ⟨.polynomial 84, [23, 98, 18, 103, 22], ⟨478, true, (174191/1000000)⟩⟩, ⟨.polynomial 23, [12, 17, 118, 35, 92], ⟨129, true, (127947/1000000)⟩⟩, ⟨.polynomial 85, [36, 48, 11, 105, 78], ⟨279, true, (11009/62500)⟩⟩, ⟨.polynomial 111, [24, 122, 18, 124, 115, 65, 97], ⟨126, true, (12157/100000)⟩⟩]
def state75 : List Endpoint := [⟨126, true, (12157/100000)⟩, ⟨279, true, (11009/62500)⟩, ⟨129, true, (127947/1000000)⟩, ⟨478, true, (174191/1000000)⟩, ⟨16, true, (17299/100000)⟩, ⟨59, true, (139417/1000000)⟩, ⟨345, true, (32467/250000)⟩, ⟨457, true, (97457/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 28, [20, 16, 2, 74, 38, 4, 91], ⟨69, true, (200667/1000000)⟩⟩, ⟨.polynomial 29, [11, 0, 64, 17, 39, 121, 90], ⟨46, true, (150207/1000000)⟩⟩, ⟨.polynomial 112, [22, 125, 123, 74, 67, 113, 57], ⟨14, true, (117609/500000)⟩⟩, ⟨.polynomial 100, [20, 63, 65, 126, 35, 114, 70], ⟨18, true, (252663/1000000)⟩⟩, ⟨.polynomial 37, [24, 123, 6, 76, 42, 115, 95], ⟨369, true, (3353/25000)⟩⟩, ⟨.polynomial 38, [15, 0, 68, 124, 43, 65, 94], ⟨346, true, (20233/125000)⟩⟩, ⟨.polynomial 41, [45, 114, 23, 77, 72, 13, 67], ⟨47, true, (150987/1000000)⟩⟩, ⟨.polynomial 113, [46, 10, 19, 0, 42, 14, 101], ⟨347, true, (1279/6250)⟩⟩]
def state76 : List Endpoint := [⟨347, true, (1279/6250)⟩, ⟨47, true, (150987/1000000)⟩, ⟨346, true, (20233/125000)⟩, ⟨369, true, (3353/25000)⟩, ⟨18, true, (252663/1000000)⟩, ⟨14, true, (117609/500000)⟩, ⟨46, true, (150207/1000000)⟩, ⟨69, true, (200667/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨347, true, (1279/6250)⟩, ⟨47, true, (150987/1000000)⟩, ⟨346, true, (20233/125000)⟩, ⟨369, true, (3353/25000)⟩, ⟨18, true, (252663/1000000)⟩, ⟨14, true, (117609/500000)⟩, ⟨46, true, (150207/1000000)⟩, ⟨126, true, (12157/100000)⟩, ⟨279, true, (11009/62500)⟩, ⟨129, true, (127947/1000000)⟩, ⟨478, true, (174191/1000000)⟩, ⟨16, true, (17299/100000)⟩, ⟨59, true, (139417/1000000)⟩, ⟨345, true, (32467/250000)⟩, ⟨457, true, (97457/1000000)⟩, ⟨357, true, (18427/125000)⟩, ⟨456, true, (198397/1000000)⟩, ⟨248, true, (2238/15625)⟩, ⟨356, true, (35269/200000)⟩, ⟨358, true, (65423/500000)⟩, ⟨269, true, (3687/25000)⟩, ⟨26, true, (9709/100000)⟩, ⟨15, true, (70879/500000)⟩, ⟨27, true, (19643/100000)⟩, ⟨156, true, (47287/125000)⟩, ⟨149, true, (153987/500000)⟩, ⟨278, true, (379679/1000000)⟩, ⟨258, true, (102117/250000)⟩, ⟨279, false, (404763/1000000)⟩, ⟨247, true, (75691/200000)⟩, ⟨124, true, (492499/1000000)⟩, ⟨58, true, (245773/500000)⟩, ⟨56, true, (3759/10000)⟩, ⟨38, true, (153987/500000)⟩, ⟨249, true, (732091/1000000)⟩, ⟨35, true, (365787/500000)⟩, ⟨367, true, (32931/250000)⟩, ⟨78, true, (138711/500000)⟩, ⟨67, true, (1899/10000)⟩, ⟨37, true, (85273/200000)⟩, ⟨379, false, (13703/40000)⟩, ⟨179, true, (60987/500000)⟩, ⟨146, true, (139297/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨135, false, (21769/25000)⟩, ⟨489, true, (71661/200000)⟩, ⟨128, true, (212237/500000)⟩, ⟨13, true, (356489/1000000)⟩, ⟨34, true, (201741/500000)⟩, ⟨379, true, (68021/500000)⟩, ⟨79, true, (80963/500000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 32, 34, 35, 36, 40, 41, 43, 46, 47, 49, 52, 53, 54, 55, 60, 66, 68, 69, 71, 72, 74, 76, 77, 78, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 87, [86, 45, 26, 80, 27, 78, 61], ⟨578, true, (60841/500000)⟩⟩, ⟨.polynomial 43, [20, 12, 32, 83, 34, 25, 70], ⟨168, true, (106029/500000)⟩⟩, ⟨.polynomial 45, [32, 75, 27, 28, 11, 12, 63], ⟨178, true, (105579/500000)⟩⟩, ⟨.polynomial 90, [51, 76, 86, 53, 36, 81, 43], ⟨48, true, (237099/1000000)⟩⟩, ⟨.polynomial 46, [39, 45, 26, 53, 51, 78, 48], ⟨79, true, (81349/500000)⟩⟩, ⟨.polynomial 47, [40, 78, 24, 0, 38, 79, 70], ⟨379, true, (136231/1000000)⟩⟩, ⟨.polynomial 114, [36, 79, 52, 84, 23, 47, 34], ⟨148, true, (253849/1000000)⟩⟩, ⟨.polynomial 48, [28, 13, 95], ⟨24, true, (340297/1000000)⟩⟩]
def state77 : List Endpoint := [⟨24, true, (340297/1000000)⟩, ⟨148, true, (253849/1000000)⟩, ⟨379, true, (136231/1000000)⟩, ⟨79, true, (81349/500000)⟩, ⟨48, true, (237099/1000000)⟩, ⟨178, true, (105579/500000)⟩, ⟨168, true, (106029/500000)⟩, ⟨578, true, (60841/500000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 49, [31, 101, 94], ⟨25, true, (38243/100000)⟩⟩, ⟨.polynomial 91, [103, 15, 11], ⟨34, true, (405071/1000000)⟩⟩, ⟨.polynomial 92, [79, 104, 42], ⟨356, false, (100703/250000)⟩⟩, ⟨.polynomial 50, [105, 22, 93], ⟨13, true, (35899/100000)⟩⟩, ⟨.polynomial 102, [13, 105, 26], ⟨45, true, (85361/250000)⟩⟩, ⟨.polynomial 103, [14, 8, 91], ⟨49, true, (81337/200000)⟩⟩, ⟨.polynomial 53, [107, 51, 13], ⟨58, true, (61513/125000)⟩⟩, ⟨.polynomial 54, [105, 102, 33], ⟨235, true, (72469/200000)⟩⟩]
def state78 : List Endpoint := [⟨235, true, (72469/200000)⟩, ⟨58, true, (61513/125000)⟩, ⟨49, true, (81337/200000)⟩, ⟨45, true, (85361/250000)⟩, ⟨13, true, (35899/100000)⟩, ⟨356, false, (100703/250000)⟩, ⟨34, true, (405071/1000000)⟩, ⟨25, true, (38243/100000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 104, [106, 36, 19], ⟨239, true, (1873/5000)⟩⟩, ⟨.polynomial 55, [105, 104, 33], ⟨245, true, (384397/1000000)⟩⟩, ⟨.polynomial 117, [106, 25, 60], ⟨124, true, (123291/250000)⟩⟩, ⟨.polynomial 57, [105, 27, 93], ⟨259, true, (11317/31250)⟩⟩, ⟨.polynomial 58, [27, 104, 18], ⟨128, true, (106657/250000)⟩⟩, ⟨.polynomial 59, [36, 15, 95], ⟨359, true, (376647/1000000)⟩⟩, ⟨.polynomial 60, [32, 100, 95], ⟨489, true, (360191/1000000)⟩⟩, ⟨.polynomial 62, [100, 22, 20], ⟨158, true, (5323/12500)⟩⟩]
def state79 : List Endpoint := [⟨158, true, (5323/12500)⟩, ⟨489, true, (360191/1000000)⟩, ⟨359, true, (376647/1000000)⟩, ⟨128, true, (106657/250000)⟩, ⟨259, true, (11317/31250)⟩, ⟨124, true, (123291/250000)⟩, ⟨245, true, (384397/1000000)⟩, ⟨239, true, (1873/5000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 118, [37], ⟨135, false, (217533/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [97, 111, 118, 48, 60, 9], ⟨357, true, (147441/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [98, 112, 119, 49, 13, 8], ⟨457, true, (9783/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [98, 111, 118, 48, 32, 8, 20], ⟨146, true, (70759/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [99, 112, 119, 49, 29, 57, 38], ⟨467, true, (97187/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [100, 113, 120, 50, 15, 63, 6], ⟨469, true, (86463/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [99, 48, 62, 124, 97, 8], ⟨369, false, (342869/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [100, 5, 124, 70, 127, 22], ⟨27, true, (196973/1000000)⟩⟩]
def state80 : List Endpoint := [⟨27, true, (196973/1000000)⟩, ⟨369, false, (342869/1000000)⟩, ⟨469, true, (86463/200000)⟩, ⟨467, true, (97187/500000)⟩, ⟨146, true, (70759/250000)⟩, ⟨457, true, (9783/100000)⟩, ⟨357, true, (147441/1000000)⟩, ⟨135, false, (217533/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [100, 114, 43, 126, 17, 51, 8], ⟨568, true, (224033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [86, 69, 71, 127, 68, 7], ⟨356, true, (5511/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [88, 109, 72, 127, 67, 53, 77], ⟨378, true, (15377/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [99, 117, 42, 125, 61, 0, 32], ⟨678, true, (96999/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [100, 118, 43, 126, 44, 30, 77], ⟨679, true, (16539/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [100, 53, 124, 125, 29, 28], ⟨26, true, (97411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [101, 54, 125, 126, 72, 18], ⟨269, true, (147483/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [91, 10, 124, 127, 48, 64, 80], ⟨169, true, (152893/1000000)⟩⟩]
def state81 : List Endpoint := [⟨169, true, (152893/1000000)⟩, ⟨269, true, (147483/1000000)⟩, ⟨26, true, (97411/1000000)⟩, ⟨679, true, (16539/125000)⟩, ⟨678, true, (96999/500000)⟩, ⟨378, true, (15377/100000)⟩, ⟨356, true, (5511/31250)⟩, ⟨568, true, (224033/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨169, true, (152893/1000000)⟩, ⟨269, true, (147483/1000000)⟩, ⟨26, true, (97411/1000000)⟩, ⟨679, true, (16539/125000)⟩, ⟨678, true, (96999/500000)⟩, ⟨356, true, (5511/31250)⟩, ⟨568, true, (224033/1000000)⟩, ⟨27, true, (196973/1000000)⟩, ⟨369, false, (342869/1000000)⟩, ⟨469, true, (86463/200000)⟩, ⟨467, true, (97187/500000)⟩, ⟨146, true, (70759/250000)⟩, ⟨457, true, (9783/100000)⟩, ⟨357, true, (147441/1000000)⟩, ⟨135, false, (217533/250000)⟩, ⟨158, true, (5323/12500)⟩, ⟨489, true, (360191/1000000)⟩, ⟨128, true, (106657/250000)⟩, ⟨245, true, (384397/1000000)⟩, ⟨239, true, (1873/5000)⟩, ⟨58, true, (61513/125000)⟩, ⟨49, true, (81337/200000)⟩, ⟨13, true, (35899/100000)⟩, ⟨356, false, (100703/250000)⟩, ⟨34, true, (405071/1000000)⟩, ⟨379, true, (136231/1000000)⟩, ⟨79, true, (81349/500000)⟩, ⟨48, true, (237099/1000000)⟩, ⟨168, true, (106029/500000)⟩, ⟨578, true, (60841/500000)⟩, ⟨347, true, (1279/6250)⟩, ⟨47, true, (150987/1000000)⟩, ⟨346, true, (20233/125000)⟩, ⟨369, true, (3353/25000)⟩, ⟨18, true, (252663/1000000)⟩, ⟨46, true, (150207/1000000)⟩, ⟨126, true, (12157/100000)⟩, ⟨279, true, (11009/62500)⟩, ⟨129, true, (127947/1000000)⟩, ⟨16, true, (17299/100000)⟩, ⟨59, true, (139417/1000000)⟩, ⟨345, true, (32467/250000)⟩, ⟨248, true, (2238/15625)⟩, ⟨156, true, (47287/125000)⟩, ⟨149, true, (153987/500000)⟩, ⟨247, true, (75691/200000)⟩, ⟨56, true, (3759/10000)⟩, ⟨38, true, (153987/500000)⟩, ⟨249, true, (732091/1000000)⟩, ⟨35, true, (365787/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 25, 26, 28, 29, 30, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 51, 52, 53, 57, 64, 65, 69, 72, 73, 74, 75, 81, 83, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [62, 9, 1, 89, 18, 81], ⟨456, true, (199527/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [63, 80, 38, 46, 20, 61], ⟨379, false, (339971/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [61, 80, 82, 14, 26, 51, 24], ⟨37, true, (428323/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [62, 81, 83, 15, 38, 49, 42], ⟨67, true, (191551/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [63, 82, 84, 16, 31, 24, 38], ⟨78, true, (7051/25000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [57, 8, 84, 15, 53, 6], ⟨279, true, (176227/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [64, 80, 81, 35, 11, 57, 39], ⟨367, true, (13179/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [65, 81, 82, 36, 50, 35, 7], ⟨167, true, (38529/200000)⟩⟩]
def state82 : List Endpoint := [⟨167, true, (38529/200000)⟩, ⟨367, true, (13179/100000)⟩, ⟨279, true, (176227/1000000)⟩, ⟨78, true, (7051/25000)⟩, ⟨67, true, (191551/1000000)⟩, ⟨37, true, (428323/1000000)⟩, ⟨379, false, (339971/1000000)⟩, ⟨456, true, (199527/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 0, [1, 84], ⟨35, true, (18291/25000)⟩⟩, ⟨.polynomial 1, [95, 12], ⟨249, true, (366081/500000)⟩⟩, ⟨.polynomial 105, [12, 45, 99], ⟨24, true, (170309/500000)⟩⟩, ⟨.polynomial 2, [18, 105, 98], ⟨25, true, (382973/1000000)⟩⟩, ⟨.polynomial 106, [43, 106, 24], ⟨45, true, (341817/1000000)⟩⟩, ⟨.polynomial 70, [107, 9, 89], ⟨56, true, (377551/1000000)⟩⟩, ⟨.polynomial 95, [108, 9, 43], ⟨58, true, (248361/500000)⟩⟩, ⟨.polynomial 107, [106, 103, 20], ⟨235, true, (22647/62500)⟩⟩]
def state83 : List Endpoint := [⟨235, true, (22647/62500)⟩, ⟨58, true, (248361/500000)⟩, ⟨56, true, (377551/1000000)⟩, ⟨45, true, (341817/1000000)⟩, ⟨25, true, (382973/1000000)⟩, ⟨24, true, (170309/500000)⟩, ⟨249, true, (366081/500000)⟩, ⟨35, true, (18291/25000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 71, [107, 17, 49], ⟨239, true, (374603/1000000)⟩⟩, ⟨.polynomial 4, [106, 105, 16], ⟨245, true, (385527/1000000)⟩⟩, ⟨.polynomial 119, [107, 54, 29], ⟨124, true, (248803/500000)⟩⟩, ⟨.polynomial 72, [108, 105, 29], ⟨247, true, (190187/500000)⟩⟩, ⟨.polynomial 73, [82, 0, 99], ⟨279, false, (100711/250000)⟩⟩, ⟨.polynomial 75, [109, 106, 27], ⟨258, true, (410033/1000000)⟩⟩, ⟨.polynomial 76, [109, 16, 97], ⟨259, true, (362227/1000000)⟩⟩, ⟨.polynomial 77, [109, 108, 27], ⟨278, true, (189999/500000)⟩⟩]
def state84 : List Endpoint := [⟨278, true, (189999/500000)⟩, ⟨259, true, (362227/1000000)⟩, ⟨258, true, (410033/1000000)⟩, ⟨279, false, (100711/250000)⟩, ⟨247, true, (190187/500000)⟩, ⟨124, true, (248803/500000)⟩, ⟨245, true, (385527/1000000)⟩, ⟨239, true, (374603/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 78, [37, 49, 99], ⟨359, true, (11771/31250)⟩⟩, ⟨.polynomial 81, [103, 101, 17], ⟨156, true, (75729/200000)⟩⟩, ⟨.polynomial 120, [123, 120, 14, 23, 96], ⟨27, true, (99049/500000)⟩⟩, ⟨.polynomial 6, [18, 120, 49, 67, 95], ⟨15, true, (142459/1000000)⟩⟩, ⟨.polynomial 108, [17, 116, 16, 117, 92], ⟨26, true, (97527/1000000)⟩⟩, ⟨.polynomial 7, [18, 67, 125, 19, 92], ⟨29, true, (319/2500)⟩⟩, ⟨.polynomial 9, [120, 20, 13, 72, 91], ⟨234, true, (27789/200000)⟩⟩, ⟨.polynomial 11, [120, 8, 21, 119, 95], ⟨269, true, (9219/62500)⟩⟩]
def state85 : List Endpoint := [⟨269, true, (9219/62500)⟩, ⟨234, true, (27789/200000)⟩, ⟨29, true, (319/2500)⟩, ⟨26, true, (97527/1000000)⟩, ⟨15, true, (142459/1000000)⟩, ⟨27, true, (99049/500000)⟩, ⟨156, true, (75729/200000)⟩, ⟨359, true, (11771/31250)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨269, true, (9219/62500)⟩, ⟨234, true, (27789/200000)⟩, ⟨29, true, (319/2500)⟩, ⟨26, true, (97527/1000000)⟩, ⟨15, true, (142459/1000000)⟩, ⟨27, true, (99049/500000)⟩, ⟨156, true, (75729/200000)⟩, ⟨359, true, (11771/31250)⟩, ⟨278, true, (189999/500000)⟩, ⟨258, true, (410033/1000000)⟩, ⟨279, false, (100711/250000)⟩, ⟨247, true, (190187/500000)⟩, ⟨124, true, (248803/500000)⟩, ⟨245, true, (385527/1000000)⟩, ⟨235, true, (22647/62500)⟩, ⟨58, true, (248361/500000)⟩, ⟨56, true, (377551/1000000)⟩, ⟨45, true, (341817/1000000)⟩, ⟨249, true, (366081/500000)⟩, ⟨35, true, (18291/25000)⟩, ⟨367, true, (13179/100000)⟩, ⟨78, true, (7051/25000)⟩, ⟨67, true, (191551/1000000)⟩, ⟨37, true, (428323/1000000)⟩, ⟨379, false, (339971/1000000)⟩, ⟨679, true, (16539/125000)⟩, ⟨369, false, (342869/1000000)⟩, ⟨469, true, (86463/200000)⟩, ⟨146, true, (70759/250000)⟩, ⟨357, true, (147441/1000000)⟩, ⟨135, false, (217533/250000)⟩, ⟨158, true, (5323/12500)⟩, ⟨489, true, (360191/1000000)⟩, ⟨128, true, (106657/250000)⟩, ⟨49, true, (81337/200000)⟩, ⟨13, true, (35899/100000)⟩, ⟨356, false, (100703/250000)⟩, ⟨34, true, (405071/1000000)⟩, ⟨379, true, (136231/1000000)⟩, ⟨79, true, (81349/500000)⟩, ⟨347, true, (1279/6250)⟩, ⟨47, true, (150987/1000000)⟩, ⟨346, true, (20233/125000)⟩, ⟨46, true, (150207/1000000)⟩, ⟨345, true, (32467/250000)⟩, ⟨149, true, (153987/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 23, 25, 27, 28, 29, 30, 35, 40, 41, 43, 45, 46, 47, 48, 49, 53, 54, 55, 56, 57, 58, 62, 63, 64, 67, 73, 76, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 12, [19, 81, 46, 44, 68], ⟨358, true, (8193/62500)⟩⟩, ⟨.polynomial 97, [20, 21, 93, 30, 52], ⟨356, true, (176443/1000000)⟩⟩, ⟨.polynomial 15, [3, 34, 20, 83, 59], ⟨248, true, (28743/200000)⟩⟩, ⟨.polynomial 109, [16, 30, 89, 81, 62], ⟨456, true, (40017/200000)⟩⟩, ⟨.polynomial 18, [23, 88, 95, 18, 74], ⟨357, true, (147451/1000000)⟩⟩, ⟨.polynomial 121, [96, 14, 20, 89, 75], ⟨578, true, (61107/500000)⟩⟩, ⟨.polynomial 115, [25, 85, 23, 5, 69], ⟨345, true, (130323/1000000)⟩⟩, ⟨.polynomial 19, [26, 81, 11, 14, 37], ⟨59, true, (139867/1000000)⟩⟩]
def state86 : List Endpoint := [⟨59, true, (139867/1000000)⟩, ⟨345, true, (130323/1000000)⟩, ⟨578, true, (61107/500000)⟩, ⟨357, true, (147451/1000000)⟩, ⟨456, true, (40017/200000)⟩, ⟨248, true, (28743/200000)⟩, ⟨356, true, (176443/1000000)⟩, ⟨358, true, (8193/62500)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 21, [100, 14, 24, 88, 44], ⟨16, true, (43647/250000)⟩⟩, ⟨.polynomial 122, [95, 15, 94, 37, 62], ⟨126, true, (24419/200000)⟩⟩, ⟨.polynomial 123, [51, 94, 101, 21, 64], ⟨457, true, (1532/15625)⟩⟩, ⟨.polynomial 84, [22, 82, 19, 87, 21], ⟨478, true, (87769/500000)⟩⟩, ⟨.polynomial 23, [14, 57, 102, 30, 76], ⟨129, true, (16009/125000)⟩⟩, ⟨.polynomial 85, [31, 38, 13, 89, 62], ⟨279, true, (35249/200000)⟩⟩, ⟨.polynomial 28, [59, 17, 1, 57, 32, 5, 74], ⟨69, true, (5059/25000)⟩⟩, ⟨.polynomial 29, [12, 0, 47, 18, 33, 104, 73], ⟨46, true, (150991/1000000)⟩⟩]
def state87 : List Endpoint := [⟨46, true, (150991/1000000)⟩, ⟨69, true, (5059/25000)⟩, ⟨279, true, (35249/200000)⟩, ⟨129, true, (16009/125000)⟩, ⟨478, true, (87769/500000)⟩, ⟨457, true, (1532/15625)⟩, ⟨126, true, (24419/200000)⟩, ⟨16, true, (43647/250000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 112, [61, 108, 106, 58, 50, 96, 42], ⟨14, true, (59437/250000)⟩⟩, ⟨.polynomial 100, [21, 65, 48, 109, 32, 97, 53], ⟨18, true, (51227/200000)⟩⟩, ⟨.polynomial 37, [63, 106, 5, 60, 36, 98, 78], ⟨369, true, (134217/1000000)⟩⟩, ⟨.polynomial 38, [16, 0, 51, 107, 37, 67, 77], ⟨346, true, (40541/250000)⟩⟩, ⟨.polynomial 41, [39, 97, 24, 60, 55, 9, 50], ⟨47, true, (152153/1000000)⟩⟩, ⟨.polynomial 113, [40, 9, 20, 0, 67, 10, 84], ⟨347, true, (206221/1000000)⟩⟩, ⟨.polynomial 43, [21, 13, 37, 102, 68, 28, 89], ⟨168, true, (106511/500000)⟩⟩, ⟨.polynomial 45, [35, 94, 68, 31, 10, 11, 82], ⟨178, true, (106017/500000)⟩⟩]
def state88 : List Endpoint := [⟨178, true, (106017/500000)⟩, ⟨168, true, (106511/500000)⟩, ⟨347, true, (206221/1000000)⟩, ⟨47, true, (152153/1000000)⟩, ⟨346, true, (40541/250000)⟩, ⟨369, true, (134217/1000000)⟩, ⟨18, true, (51227/200000)⟩, ⟨14, true, (59437/250000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 90, [61, 95, 105, 63, 70, 100, 48], ⟨48, true, (239561/1000000)⟩⟩, ⟨.polynomial 46, [44, 72, 29, 63, 60, 97, 55], ⟨79, true, (163233/1000000)⟩⟩, ⟨.polynomial 47, [45, 97, 25, 0, 72, 98, 89], ⟨379, true, (34091/250000)⟩⟩, ⟨.polynomial 114, [39, 98, 60, 103, 24, 74, 37], ⟨148, true, (256881/1000000)⟩⟩, ⟨.polynomial 48, [31, 12, 114], ⟨24, true, (170759/500000)⟩⟩, ⟨.polynomial 49, [34, 120, 113], ⟨25, true, (192049/500000)⟩⟩, ⟨.polynomial 91, [122, 14, 10], ⟨34, true, (81231/200000)⟩⟩, ⟨.polynomial 92, [98, 123, 47], ⟨356, false, (401161/1000000)⟩⟩]
def state89 : List Endpoint := [⟨356, false, (401161/1000000)⟩, ⟨34, true, (81231/200000)⟩, ⟨25, true, (192049/500000)⟩, ⟨24, true, (170759/500000)⟩, ⟨148, true, (256881/1000000)⟩, ⟨379, true, (34091/250000)⟩, ⟨79, true, (163233/1000000)⟩, ⟨48, true, (239561/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨356, false, (401161/1000000)⟩, ⟨34, true, (81231/200000)⟩, ⟨25, true, (192049/500000)⟩, ⟨24, true, (170759/500000)⟩, ⟨148, true, (256881/1000000)⟩, ⟨379, true, (34091/250000)⟩, ⟨79, true, (163233/1000000)⟩, ⟨48, true, (239561/1000000)⟩, ⟨178, true, (106017/500000)⟩, ⟨168, true, (106511/500000)⟩, ⟨347, true, (206221/1000000)⟩, ⟨47, true, (152153/1000000)⟩, ⟨346, true, (40541/250000)⟩, ⟨369, true, (134217/1000000)⟩, ⟨18, true, (51227/200000)⟩, ⟨14, true, (59437/250000)⟩, ⟨46, true, (150991/1000000)⟩, ⟨279, true, (35249/200000)⟩, ⟨129, true, (16009/125000)⟩, ⟨478, true, (87769/500000)⟩, ⟨457, true, (1532/15625)⟩, ⟨126, true, (24419/200000)⟩, ⟨16, true, (43647/250000)⟩, ⟨59, true, (139867/1000000)⟩, ⟨345, true, (130323/1000000)⟩, ⟨578, true, (61107/500000)⟩, ⟨357, true, (147451/1000000)⟩, ⟨456, true, (40017/200000)⟩, ⟨248, true, (28743/200000)⟩, ⟨356, true, (176443/1000000)⟩, ⟨358, true, (8193/62500)⟩, ⟨26, true, (97527/1000000)⟩, ⟨27, true, (99049/500000)⟩, ⟨156, true, (75729/200000)⟩, ⟨278, true, (189999/500000)⟩, ⟨258, true, (410033/1000000)⟩, ⟨247, true, (190187/500000)⟩, ⟨56, true, (377551/1000000)⟩, ⟨249, true, (366081/500000)⟩, ⟨35, true, (18291/25000)⟩, ⟨367, true, (13179/100000)⟩, ⟨78, true, (7051/25000)⟩, ⟨67, true, (191551/1000000)⟩, ⟨37, true, (428323/1000000)⟩, ⟨146, true, (70759/250000)⟩, ⟨149, true, (153987/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨13, false, (511667703/781250000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 35, 37, 38, 40, 41, 43, 48, 50, 51, 52, 53, 54, 55, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 50, [92, 22, 80], ⟨13, true, (90147/250000)⟩⟩, ⟨.polynomial 102, [12, 92, 21], ⟨45, true, (343201/1000000)⟩⟩, ⟨.polynomial 103, [13, 8, 78], ⟨49, true, (204193/500000)⟩⟩, ⟨.polynomial 53, [94, 44, 28], ⟨58, true, (248627/500000)⟩⟩, ⟨.polynomial 54, [92, 89, 33], ⟨235, true, (362443/1000000)⟩⟩, ⟨.polynomial 55, [91, 90, 32], ⟨245, true, (77217/200000)⟩⟩, ⟨.polynomial 117, [92, 27, 50], ⟨124, true, (498131/1000000)⟩⟩, ⟨.polynomial 57, [91, 24, 79], ⟨259, true, (72449/200000)⟩⟩]
def state90 : List Endpoint := [⟨259, true, (72449/200000)⟩, ⟨124, true, (498131/1000000)⟩, ⟨245, true, (77217/200000)⟩, ⟨235, true, (362443/1000000)⟩, ⟨58, true, (248627/500000)⟩, ⟨49, true, (204193/500000)⟩, ⟨45, true, (343201/1000000)⟩, ⟨13, true, (90147/250000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 58, [29, 90, 17], ⟨128, true, (428117/1000000)⟩⟩, ⟨.polynomial 59, [35, 14, 81], ⟨359, true, (75363/200000)⟩⟩, ⟨.polynomial 60, [29, 86, 81], ⟨489, true, (180769/500000)⟩⟩, ⟨.polynomial 62, [86, 36, 19], ⟨158, true, (26703/62500)⟩⟩, ⟨.polynomial 118, [36], ⟨135, false, (869677/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [83, 97, 104, 45, 52, 8], ⟨357, true, (147463/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [84, 98, 105, 46, 12, 8], ⟨457, true, (19659/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [85, 99, 106, 47, 11, 50], ⟨578, true, (61143/500000)⟩⟩]
def state91 : List Endpoint := [⟨578, true, (61143/500000)⟩, ⟨457, true, (19659/200000)⟩, ⟨357, true, (147463/1000000)⟩, ⟨135, false, (869677/1000000)⟩, ⟨158, true, (26703/62500)⟩, ⟨489, true, (180769/500000)⟩, ⟨359, true, (75363/200000)⟩, ⟨128, true, (428117/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [85, 98, 105, 47, 31, 9, 20], ⟨146, true, (71523/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 99, 106, 48, 28, 53, 36], ⟨467, true, (97861/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [87, 100, 107, 49, 15, 56, 7], ⟨469, true, (433503/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [86, 48, 56, 111, 84, 9], ⟨369, false, (341281/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [87, 6, 111, 63, 114, 22], ⟨27, true, (198651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [87, 101, 43, 113, 17, 51, 9], ⟨568, true, (225137/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [73, 62, 64, 114, 61, 8], ⟨356, true, (88223/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [75, 96, 65, 114, 69, 53, 71], ⟨378, true, (153873/1000000)⟩⟩]
def state92 : List Endpoint := [⟨378, true, (153873/1000000)⟩, ⟨356, true, (88223/500000)⟩, ⟨568, true, (225137/1000000)⟩, ⟨27, true, (198651/1000000)⟩, ⟨369, false, (341281/1000000)⟩, ⟨469, true, (433503/1000000)⟩, ⟨467, true, (97861/500000)⟩, ⟨146, true, (71523/250000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [86, 104, 45, 112, 58, 0, 32], ⟨678, true, (194241/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [87, 105, 46, 113, 42, 30, 72], ⟨679, true, (132363/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [87, 53, 111, 112, 29, 28], ⟨26, true, (489/5000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [88, 54, 112, 113, 65, 19], ⟨269, true, (147507/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [78, 10, 111, 114, 46, 73, 75], ⟨169, true, (38237/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [88, 10, 1, 115, 23, 107], ⟨456, true, (200883/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [86, 105, 107, 15, 31, 69, 29], ⟨37, true, (214791/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [87, 106, 108, 16, 47, 68, 53], ⟨67, true, (602/3125)⟩⟩]
def state93 : List Endpoint := [⟨67, true, (602/3125)⟩, ⟨37, true, (214791/500000)⟩, ⟨456, true, (200883/1000000)⟩, ⟨169, true, (38237/250000)⟩, ⟨269, true, (147507/1000000)⟩, ⟨26, true, (489/5000)⟩, ⟨679, true, (132363/1000000)⟩, ⟨678, true, (194241/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨67, true, (602/3125)⟩, ⟨37, true, (214791/500000)⟩, ⟨456, true, (200883/1000000)⟩, ⟨169, true, (38237/250000)⟩, ⟨269, true, (147507/1000000)⟩, ⟨26, true, (489/5000)⟩, ⟨679, true, (132363/1000000)⟩, ⟨678, true, (194241/1000000)⟩, ⟨356, true, (88223/500000)⟩, ⟨568, true, (225137/1000000)⟩, ⟨27, true, (198651/1000000)⟩, ⟨369, false, (341281/1000000)⟩, ⟨469, true, (433503/1000000)⟩, ⟨467, true, (97861/500000)⟩, ⟨146, true, (71523/250000)⟩, ⟨578, true, (61143/500000)⟩, ⟨457, true, (19659/200000)⟩, ⟨357, true, (147463/1000000)⟩, ⟨135, false, (869677/1000000)⟩, ⟨489, true, (180769/500000)⟩, ⟨128, true, (428117/1000000)⟩, ⟨58, true, (248627/500000)⟩, ⟨49, true, (204193/500000)⟩, ⟨13, true, (90147/250000)⟩, ⟨356, false, (401161/1000000)⟩, ⟨379, true, (34091/250000)⟩, ⟨48, true, (239561/1000000)⟩, ⟨168, true, (106511/500000)⟩, ⟨347, true, (206221/1000000)⟩, ⟨47, true, (152153/1000000)⟩, ⟨346, true, (40541/250000)⟩, ⟨369, true, (134217/1000000)⟩, ⟨18, true, (51227/200000)⟩, ⟨46, true, (150991/1000000)⟩, ⟨129, true, (16009/125000)⟩, ⟨126, true, (24419/200000)⟩, ⟨59, true, (139867/1000000)⟩, ⟨345, true, (130323/1000000)⟩, ⟨248, true, (28743/200000)⟩, ⟨156, true, (75729/200000)⟩, ⟨249, true, (366081/500000)⟩, ⟨149, true, (153987/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 28, 29, 31, 32, 37, 39, 41, 42, 43, 44, 45, 46, 48, 50, 53, 55, 56, 60, 65, 70, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [52, 70, 72, 16, 26, 21, 32], ⟨78, true, (285137/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [46, 7, 72, 14, 41, 5], ⟨279, true, (35261/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [53, 68, 69, 17, 10, 46, 33], ⟨367, true, (16479/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [54, 69, 70, 18, 42, 30, 6], ⟨167, true, (48217/250000)⟩⟩, ⟨.polynomial 0, [1, 72], ⟨35, true, (365841/500000)⟩⟩, ⟨.polynomial 1, [83, 11], ⟨249, true, (732213/1000000)⟩⟩, ⟨.polynomial 105, [11, 39, 87], ⟨24, true, (341791/1000000)⟩⟩, ⟨.polynomial 2, [17, 93, 86], ⟨25, true, (384651/1000000)⟩⟩]
def state94 : List Endpoint := [⟨25, true, (384651/1000000)⟩, ⟨24, true, (341791/1000000)⟩, ⟨249, true, (732213/1000000)⟩, ⟨35, true, (365841/500000)⟩, ⟨167, true, (48217/250000)⟩, ⟨367, true, (16479/125000)⟩, ⟨279, true, (35261/200000)⟩, ⟨78, true, (285137/1000000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 106, [37, 94, 24], ⟨45, true, (42931/125000)⟩⟩, ⟨.polynomial 70, [95, 9, 77], ⟨56, true, (4733/12500)⟩⟩, ⟨.polynomial 95, [96, 9, 25], ⟨58, true, (500423/1000000)⟩⟩, ⟨.polynomial 71, [94, 15, 42], ⟨239, true, (93681/250000)⟩⟩, ⟨.polynomial 4, [93, 92, 14], ⟨245, true, (386883/1000000)⟩⟩, ⟨.polynomial 119, [94, 48, 27], ⟨124, true, (501187/1000000)⟩⟩, ⟨.polynomial 72, [95, 92, 27], ⟨247, true, (190861/500000)⟩⟩, ⟨.polynomial 73, [70, 0, 86], ⟨279, false, (50187/125000)⟩⟩]
def state95 : List Endpoint := [⟨279, false, (50187/125000)⟩, ⟨247, true, (190861/500000)⟩, ⟨124, true, (501187/1000000)⟩, ⟨245, true, (386883/1000000)⟩, ⟨239, true, (93681/250000)⟩, ⟨58, true, (500423/1000000)⟩, ⟨56, true, (4733/12500)⟩, ⟨45, true, (42931/125000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 75, [96, 93, 25], ⟨258, true, (411137/1000000)⟩⟩, ⟨.polynomial 76, [96, 15, 84], ⟨259, true, (72461/200000)⟩⟩, ⟨.polynomial 77, [96, 95, 25], ⟨278, true, (380241/1000000)⟩⟩, ⟨.polynomial 78, [36, 44, 86], ⟨359, true, (376827/1000000)⟩⟩, ⟨.polynomial 81, [90, 88, 16], ⟨156, true, (94717/250000)⟩⟩, ⟨.polynomial 120, [110, 107, 13, 22, 83], ⟨27, true, (99739/500000)⟩⟩, ⟨.polynomial 6, [17, 107, 45, 58, 83], ⟨15, true, (8933/62500)⟩⟩, ⟨.polynomial 108, [16, 103, 15, 104, 80], ⟨26, true, (97911/1000000)⟩⟩]
def state96 : List Endpoint := [⟨26, true, (97911/1000000)⟩, ⟨15, true, (8933/62500)⟩, ⟨27, true, (99739/500000)⟩, ⟨156, true, (94717/250000)⟩, ⟨359, true, (376827/1000000)⟩, ⟨278, true, (380241/1000000)⟩, ⟨259, true, (72461/200000)⟩, ⟨258, true, (411137/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 7, [17, 58, 112, 18, 80], ⟨29, true, (63913/500000)⟩⟩, ⟨.polynomial 9, [107, 19, 13, 63, 79], ⟨234, true, (17397/125000)⟩⟩, ⟨.polynomial 11, [107, 8, 20, 106, 83], ⟨269, true, (147521/1000000)⟩⟩, ⟨.polynomial 12, [22, 103, 69, 64, 90], ⟨358, true, (131263/1000000)⟩⟩, ⟨.polynomial 97, [23, 25, 115, 45, 75], ⟨356, true, (22063/125000)⟩⟩, ⟨.polynomial 15, [3, 48, 23, 105, 82], ⟨248, true, (2881/20000)⟩⟩, ⟨.polynomial 109, [17, 42, 111, 103, 85], ⟨456, true, (100639/500000)⟩⟩, ⟨.polynomial 121, [117, 14, 20, 110, 96], ⟨578, true, (61431/500000)⟩⟩]
def state97 : List Endpoint := [⟨578, true, (61431/500000)⟩, ⟨456, true, (100639/500000)⟩, ⟨248, true, (2881/20000)⟩, ⟨356, true, (22063/125000)⟩, ⟨358, true, (131263/1000000)⟩, ⟨269, true, (147521/1000000)⟩, ⟨234, true, (17397/125000)⟩, ⟨29, true, (63913/500000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨578, true, (61431/500000)⟩, ⟨456, true, (100639/500000)⟩, ⟨248, true, (2881/20000)⟩, ⟨356, true, (22063/125000)⟩, ⟨358, true, (131263/1000000)⟩, ⟨269, true, (147521/1000000)⟩, ⟨29, true, (63913/500000)⟩, ⟨26, true, (97911/1000000)⟩, ⟨15, true, (8933/62500)⟩, ⟨27, true, (99739/500000)⟩, ⟨156, true, (94717/250000)⟩, ⟨359, true, (376827/1000000)⟩, ⟨278, true, (380241/1000000)⟩, ⟨258, true, (411137/1000000)⟩, ⟨279, false, (50187/125000)⟩, ⟨247, true, (190861/500000)⟩, ⟨124, true, (501187/1000000)⟩, ⟨58, true, (500423/1000000)⟩, ⟨56, true, (4733/12500)⟩, ⟨45, true, (42931/125000)⟩, ⟨249, true, (732213/1000000)⟩, ⟨35, true, (365841/500000)⟩, ⟨367, true, (16479/125000)⟩, ⟨78, true, (285137/1000000)⟩, ⟨67, true, (602/3125)⟩, ⟨37, true, (214791/500000)⟩, ⟨679, true, (132363/1000000)⟩, ⟨369, false, (341281/1000000)⟩, ⟨146, true, (71523/250000)⟩, ⟨135, false, (869677/1000000)⟩, ⟨489, true, (180769/500000)⟩, ⟨128, true, (428117/1000000)⟩, ⟨49, true, (204193/500000)⟩, ⟨13, true, (90147/250000)⟩, ⟨356, false, (401161/1000000)⟩, ⟨379, true, (34091/250000)⟩, ⟨347, true, (206221/1000000)⟩, ⟨47, true, (152153/1000000)⟩, ⟨346, true, (40541/250000)⟩, ⟨46, true, (150991/1000000)⟩, ⟨149, true, (153987/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨289, false, (438109/500000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 21, 22, 23, 26, 27, 29, 31, 32, 33, 38, 43, 46, 50, 51, 52, 54, 55, 56, 57, 60, 61, 62, 65, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.polynomial 115, [21, 73, 19, 4, 58], ⟨345, true, (32661/250000)⟩⟩, ⟨.polynomial 19, [22, 69, 9, 12, 30], ⟨59, true, (140173/1000000)⟩⟩, ⟨.polynomial 21, [87, 12, 20, 76, 36], ⟨16, true, (17561/100000)⟩⟩, ⟨.polynomial 122, [83, 13, 82, 31, 51], ⟨126, true, (1227/10000)⟩⟩, ⟨.polynomial 123, [41, 82, 88, 19, 53], ⟨457, true, (6157/62500)⟩⟩, ⟨.polynomial 84, [20, 70, 17, 75, 19], ⟨478, true, (11031/62500)⟩⟩, ⟨.polynomial 23, [12, 46, 89, 26, 65], ⟨129, true, (801/6250)⟩⟩, ⟨.polynomial 85, [27, 33, 12, 77, 51], ⟨279, true, (88159/500000)⟩⟩]
def state98 : List Endpoint := [⟨279, true, (88159/500000)⟩, ⟨129, true, (801/6250)⟩, ⟨478, true, (11031/62500)⟩, ⟨457, true, (6157/62500)⟩, ⟨126, true, (1227/10000)⟩, ⟨16, true, (17561/100000)⟩, ⟨59, true, (140173/1000000)⟩, ⟨345, true, (32661/250000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 28, [48, 15, 1, 47, 28, 5, 63], ⟨69, true, (20349/100000)⟩⟩, ⟨.polynomial 29, [11, 0, 39, 16, 29, 91, 62], ⟨46, true, (9473/62500)⟩⟩, ⟨.polynomial 112, [50, 95, 93, 48, 42, 84, 37], ⟨14, true, (1197/5000)⟩⟩, ⟨.polynomial 37, [51, 92, 4, 49, 31, 85, 66], ⟨369, true, (67141/500000)⟩⟩, ⟨.polynomial 38, [14, 0, 42, 93, 32, 55, 65], ⟨346, true, (20297/125000)⟩⟩, ⟨.polynomial 41, [34, 84, 21, 49, 46, 8, 42], ⟨47, true, (7649/50000)⟩⟩, ⟨.polynomial 113, [35, 8, 18, 0, 55, 9, 72], ⟨347, true, (648/3125)⟩⟩, ⟨.polynomial 43, [19, 12, 32, 89, 56, 25, 76], ⟨168, true, (42737/200000)⟩⟩]
def state99 : List Endpoint := [⟨168, true, (42737/200000)⟩, ⟨347, true, (648/3125)⟩, ⟨47, true, (7649/50000)⟩, ⟨346, true, (20297/125000)⟩, ⟨369, true, (67141/500000)⟩, ⟨14, true, (1197/5000)⟩, ⟨46, true, (9473/62500)⟩, ⟨69, true, (20349/100000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 45, [32, 81, 56, 28, 9, 10, 70], ⟨178, true, (212657/1000000)⟩⟩, ⟨.polynomial 46, [38, 59, 25, 52, 50, 83, 46], ⟨79, true, (16359/100000)⟩⟩, ⟨.polynomial 47, [39, 83, 22, 0, 59, 84, 76], ⟨379, true, (17057/125000)⟩⟩, ⟨.polynomial 114, [35, 84, 50, 89, 21, 61, 33], ⟨148, true, (12951/50000)⟩⟩, ⟨.polynomial 48, [27, 10, 100], ⟨24, true, (342479/1000000)⟩⟩, ⟨.polynomial 49, [30, 105, 99], ⟨25, true, (192739/500000)⟩⟩, ⟨.polynomial 91, [107, 12, 9], ⟨34, true, (12717/31250)⟩⟩, ⟨.polynomial 92, [84, 108, 41], ⟨356, false, (50009/125000)⟩⟩]
def state100 : List Endpoint := [⟨356, false, (50009/125000)⟩, ⟨34, true, (12717/31250)⟩, ⟨25, true, (192739/500000)⟩, ⟨24, true, (342479/1000000)⟩, ⟨148, true, (12951/50000)⟩, ⟨379, true, (17057/125000)⟩, ⟨79, true, (16359/100000)⟩, ⟨178, true, (212657/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 50, [109, 21, 98], ⟨13, true, (36161/100000)⟩⟩, ⟨.polynomial 102, [11, 109, 20], ⟨45, true, (86123/250000)⟩⟩, ⟨.polynomial 103, [12, 8, 96], ⟨49, true, (40957/100000)⟩⟩, ⟨.polynomial 53, [111, 50, 27], ⟨58, true, (500999/1000000)⟩⟩, ⟨.polynomial 54, [109, 107, 31], ⟨235, true, (45313/125000)⟩⟩, ⟨.polynomial 104, [110, 34, 17], ⟨239, true, (374803/1000000)⟩⟩, ⟨.polynomial 55, [110, 109, 31], ⟨245, true, (193639/500000)⟩⟩, ⟨.polynomial 117, [111, 27, 59], ⟨124, true, (15681/31250)⟩⟩]
def state101 : List Endpoint := [⟨124, true, (15681/31250)⟩, ⟨245, true, (193639/500000)⟩, ⟨239, true, (374803/1000000)⟩, ⟨235, true, (45313/125000)⟩, ⟨58, true, (500999/1000000)⟩, ⟨49, true, (40957/100000)⟩, ⟨45, true, (86123/250000)⟩, ⟨13, true, (36161/100000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 57, [110, 24, 98], ⟨259, true, (181159/500000)⟩⟩, ⟨.polynomial 60, [27, 103, 98], ⟨489, true, (5664/15625)⟩⟩, ⟨.polynomial 118, [33], ⟨135, false, (217339/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [99, 113, 119, 44, 56, 6], ⟨357, true, (147477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [100, 114, 120, 45, 10, 5], ⟨457, true, (98629/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [101, 115, 121, 46, 9, 50], ⟨578, true, (6147/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [101, 114, 120, 45, 27, 6, 18], ⟨146, true, (4503/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [102, 115, 121, 46, 25, 54, 33], ⟨467, true, (196679/1000000)⟩⟩]
def state102 : List Endpoint := [⟨467, true, (196679/1000000)⟩, ⟨146, true, (4503/15625)⟩, ⟨578, true, (6147/50000)⟩, ⟨457, true, (98629/1000000)⟩, ⟨357, true, (147477/1000000)⟩, ⟨135, false, (217339/250000)⟩, ⟨489, true, (5664/15625)⟩, ⟨259, true, (181159/500000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def kept103 : List Endpoint := [⟨467, true, (196679/1000000)⟩, ⟨146, true, (4503/15625)⟩, ⟨578, true, (6147/50000)⟩, ⟨457, true, (98629/1000000)⟩, ⟨357, true, (147477/1000000)⟩, ⟨135, false, (217339/250000)⟩, ⟨489, true, (5664/15625)⟩, ⟨259, true, (181159/500000)⟩, ⟨245, true, (193639/500000)⟩, ⟨239, true, (374803/1000000)⟩, ⟨49, true, (40957/100000)⟩, ⟨13, true, (36161/100000)⟩, ⟨356, false, (50009/125000)⟩, ⟨34, true, (12717/31250)⟩, ⟨25, true, (192739/500000)⟩, ⟨24, true, (342479/1000000)⟩, ⟨379, true, (17057/125000)⟩, ⟨79, true, (16359/100000)⟩, ⟨178, true, (212657/1000000)⟩, ⟨168, true, (42737/200000)⟩, ⟨347, true, (648/3125)⟩, ⟨47, true, (7649/50000)⟩, ⟨346, true, (20297/125000)⟩, ⟨369, true, (67141/500000)⟩, ⟨46, true, (9473/62500)⟩, ⟨279, true, (88159/500000)⟩, ⟨129, true, (801/6250)⟩, ⟨126, true, (1227/10000)⟩, ⟨16, true, (17561/100000)⟩, ⟨59, true, (140173/1000000)⟩, ⟨345, true, (32661/250000)⟩, ⟨456, true, (100639/500000)⟩, ⟨358, true, (131263/1000000)⟩, ⟨26, true, (97911/1000000)⟩, ⟨156, true, (94717/250000)⟩, ⟨278, true, (380241/1000000)⟩, ⟨247, true, (190861/500000)⟩, ⟨56, true, (4733/12500)⟩, ⟨249, true, (732213/1000000)⟩, ⟨35, true, (365841/500000)⟩, ⟨367, true, (16479/125000)⟩, ⟨67, true, (602/3125)⟩, ⟨37, true, (214791/500000)⟩, ⟨149, true, (153987/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨469, false, (313743/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (312097/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (166436636083/250000000000)⟩, ⟨145, false, (17549239049/31250000000)⟩, ⟨349, false, (12844169369/15625000000)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked103 : references state102 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 36, 37, 38, 39, 41, 44, 47, 50, 52, 55, 58, 60, 61, 62, 64, 65, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept103 := by decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [65, 76, 82, 33, 10, 38, 6], ⟨469, true, (54293/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [64, 5, 85, 43, 88, 15], ⟨27, true, (99943/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [51, 42, 43, 87, 41, 6], ⟨356, true, (88253/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [53, 72, 44, 87, 47, 35, 49], ⟨378, true, (76973/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [63, 78, 31, 85, 39, 0, 22], ⟨678, true, (12151/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [64, 79, 32, 86, 30, 21, 50], ⟨679, true, (132403/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [64, 37, 85, 86, 21, 20], ⟨26, true, (19623/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [65, 38, 86, 87, 45, 14], ⟨269, true, (147523/1000000)⟩⟩]
def state103 : List Endpoint := [⟨269, true, (147523/1000000)⟩, ⟨26, true, (19623/200000)⟩, ⟨679, true, (132403/1000000)⟩, ⟨678, true, (12151/62500)⟩, ⟨378, true, (76973/500000)⟩, ⟨356, true, (88253/500000)⟩, ⟨27, true, (99943/500000)⟩, ⟨469, true, (54293/125000)⟩] ++ kept103
theorem checked103 : replayWithCorners facts clauses kept103 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [56, 8, 85, 88, 34, 51, 53], ⟨169, true, (76493/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [65, 8, 1, 89, 17, 82], ⟨456, true, (40369/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [66, 81, 35, 46, 19, 65], ⟨379, false, (84221/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [65, 81, 83, 14, 24, 50, 22], ⟨37, true, (430403/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [66, 82, 84, 15, 36, 49, 40], ⟨67, true, (96697/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [60, 7, 84, 13, 51, 5], ⟨279, true, (35273/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [67, 81, 82, 16, 11, 60, 37], ⟨367, true, (16483/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [68, 82, 83, 17, 49, 34, 6], ⟨167, true, (193019/1000000)⟩⟩]
def state104 : List Endpoint := [⟨167, true, (193019/1000000)⟩, ⟨367, true, (16483/125000)⟩, ⟨279, true, (35273/200000)⟩, ⟨67, true, (96697/500000)⟩, ⟨37, true, (430403/1000000)⟩, ⟨379, false, (84221/250000)⟩, ⟨456, true, (40369/200000)⟩, ⟨169, true, (76493/500000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨167, true, (193019/1000000)⟩, ⟨367, true, (16483/125000)⟩, ⟨279, true, (35273/200000)⟩, ⟨67, true, (96697/500000)⟩, ⟨37, true, (430403/1000000)⟩, ⟨379, false, (84221/250000)⟩, ⟨456, true, (40369/200000)⟩, ⟨26, true, (19623/200000)⟩, ⟨679, true, (132403/1000000)⟩, ⟨678, true, (12151/62500)⟩, ⟨27, true, (99943/500000)⟩, ⟨469, true, (54293/125000)⟩, ⟨467, true, (196679/1000000)⟩, ⟨146, true, (4503/15625)⟩, ⟨357, true, (147477/1000000)⟩, ⟨135, false, (217339/250000)⟩, ⟨13, true, (36161/100000)⟩, ⟨356, false, (50009/125000)⟩, ⟨34, true, (12717/31250)⟩, ⟨379, true, (17057/125000)⟩, ⟨79, true, (16359/100000)⟩, ⟨347, true, (648/3125)⟩, ⟨47, true, (7649/50000)⟩, ⟨346, true, (20297/125000)⟩, ⟨46, true, (9473/62500)⟩, ⟨129, true, (801/6250)⟩, ⟨59, true, (140173/1000000)⟩, ⟨345, true, (32661/250000)⟩, ⟨149, true, (153987/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨469, false, (313743/500000)⟩, ⟨37, false, (312097/500000)⟩, ⟨456, false, (63/125)⟩, ⟨27, false, (63/125)⟩, ⟨249, false, (438109/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨49, false, (83850002469/100000000000)⟩, ⟨39, false, (41447505313/50000000000)⟩, ⟨35, false, (27241/31250)⟩, ⟨34, false, (3219384021/3906250000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 14, 15, 16, 17, 20, 21, 27, 28, 29, 32, 33, 36, 37, 38, 40, 42, 45, 46, 59, 60, 61, 63, 65, 67, 68, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 0, [1, 48], ⟨35, true, (365857/500000)⟩⟩, ⟨.polynomial 1, [57, 9], ⟨249, true, (732253/1000000)⟩⟩, ⟨.polynomial 105, [9, 26, 61], ⟨24, true, (342683/1000000)⟩⟩, ⟨.polynomial 2, [13, 66, 60], ⟨25, true, (192943/500000)⟩⟩, ⟨.polynomial 70, [67, 7, 52], ⟨56, true, (189697/500000)⟩⟩, ⟨.polynomial 4, [64, 63, 11], ⟨245, true, (77569/200000)⟩⟩, ⟨.polynomial 72, [65, 62, 18], ⟨247, true, (382679/1000000)⟩⟩, ⟨.polynomial 73, [42, 0, 57], ⟨279, false, (400539/1000000)⟩⟩]
def state105 : List Endpoint := [⟨279, false, (400539/1000000)⟩, ⟨247, true, (382679/1000000)⟩, ⟨245, true, (77569/200000)⟩, ⟨56, true, (189697/500000)⟩, ⟨25, true, (192943/500000)⟩, ⟨24, true, (342683/1000000)⟩, ⟨249, true, (732253/1000000)⟩, ⟨35, true, (365857/500000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 76, [65, 10, 55], ⟨259, true, (72473/200000)⟩⟩, ⟨.polynomial 77, [65, 64, 18], ⟨278, true, (5944/15625)⟩⟩, ⟨.polynomial 81, [59, 58, 10], ⟨156, true, (379019/1000000)⟩⟩, ⟨.polynomial 120, [77, 74, 7, 15, 53], ⟨27, true, (4009/20000)⟩⟩, ⟨.polynomial 6, [11, 74, 28, 38, 53], ⟨15, true, (71619/500000)⟩⟩, ⟨.polynomial 108, [10, 71, 9, 72, 50], ⟨26, true, (49099/500000)⟩⟩, ⟨.polynomial 7, [11, 39, 79, 12, 50], ⟨29, true, (25599/200000)⟩⟩, ⟨.polynomial 11, [74, 6, 13, 73, 52], ⟨269, true, (29507/200000)⟩⟩]
def state106 : List Endpoint := [⟨269, true, (29507/200000)⟩, ⟨29, true, (25599/200000)⟩, ⟨26, true, (49099/500000)⟩, ⟨15, true, (71619/500000)⟩, ⟨27, true, (4009/20000)⟩, ⟨156, true, (379019/1000000)⟩, ⟨278, true, (5944/15625)⟩, ⟨259, true, (72473/200000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 12, [15, 70, 45, 43, 59], ⟨358, true, (131387/1000000)⟩⟩, ⟨.polynomial 97, [16, 18, 81, 31, 49], ⟨356, true, (176551/1000000)⟩⟩, ⟨.polynomial 109, [12, 29, 77, 70, 53], ⟨456, true, (101063/500000)⟩⟩, ⟨.polynomial 21, [83, 8, 14, 72, 36], ⟨16, true, (176299/1000000)⟩⟩, ⟨.polynomial 122, [79, 9, 78, 33, 53], ⟨126, true, (30779/250000)⟩⟩, ⟨.polynomial 123, [43, 78, 84, 14, 55], ⟨457, true, (98841/1000000)⟩⟩, ⟨.polynomial 84, [15, 68, 12, 72, 14], ⟨478, true, (8859/50000)⟩⟩, ⟨.polynomial 23, [8, 51, 85, 21, 63], ⟨129, true, (128227/1000000)⟩⟩]
def state107 : List Endpoint := [⟨129, true, (128227/1000000)⟩, ⟨478, true, (8859/50000)⟩, ⟨457, true, (98841/1000000)⟩, ⟨126, true, (30779/250000)⟩, ⟨16, true, (176299/1000000)⟩, ⟨456, true, (101063/500000)⟩, ⟨356, true, (176551/1000000)⟩, ⟨358, true, (131387/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨129, true, (128227/1000000)⟩, ⟨478, true, (8859/50000)⟩, ⟨457, true, (98841/1000000)⟩, ⟨126, true, (30779/250000)⟩, ⟨16, true, (176299/1000000)⟩, ⟨456, true, (101063/500000)⟩, ⟨356, true, (176551/1000000)⟩, ⟨358, true, (131387/1000000)⟩, ⟨269, true, (29507/200000)⟩, ⟨26, true, (49099/500000)⟩, ⟨15, true, (71619/500000)⟩, ⟨27, true, (4009/20000)⟩, ⟨247, true, (382679/1000000)⟩, ⟨56, true, (189697/500000)⟩, ⟨249, true, (732253/1000000)⟩, ⟨35, true, (365857/500000)⟩, ⟨379, false, (84221/250000)⟩, ⟨679, true, (132403/1000000)⟩, ⟨135, false, (217339/250000)⟩, ⟨13, true, (36161/100000)⟩, ⟨34, true, (12717/31250)⟩, ⟨379, true, (17057/125000)⟩, ⟨79, true, (16359/100000)⟩, ⟨347, true, (648/3125)⟩, ⟨346, true, (20297/125000)⟩, ⟨149, true, (153987/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨469, false, (313743/500000)⟩, ⟨124, false, (109396413583/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (3274661919/5000000000)⟩, ⟨58, false, (86592615943/100000000000)⟩, ⟨28, false, (370901275469/687500000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 17, 19, 22, 23, 29, 32, 39, 40, 42, 43, 44, 45, 47, 52, 53, 54, 55, 60, 61, 62, 63, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.polynomial 85, [14, 17, 8, 39, 28], ⟨279, true, (1411/8000)⟩⟩, ⟨.polynomial 37, [26, 48, 1, 25, 15, 42, 30], ⟨369, true, (13433/100000)⟩⟩, ⟨.polynomial 41, [17, 42, 12, 25, 21, 4, 20], ⟨47, true, (76777/500000)⟩⟩, ⟨.polynomial 90, [23, 38, 45, 25, 29, 42, 19], ⟨48, true, (6063/25000)⟩⟩, ⟨.polynomial 46, [19, 31, 14, 25, 23, 40, 22], ⟨79, true, (40957/250000)⟩⟩, ⟨.polynomial 47, [20, 40, 12, 0, 31, 41, 37], ⟨379, true, (136519/1000000)⟩⟩, ⟨.polynomial 124, [15, 54, 49], ⟨28, true, (142099/500000)⟩⟩, ⟨.polynomial 50, [58, 11, 48], ⟨13, true, (362299/1000000)⟩⟩]
def state108 : List Endpoint := [⟨13, true, (362299/1000000)⟩, ⟨28, true, (142099/500000)⟩, ⟨379, true, (136519/1000000)⟩, ⟨79, true, (40957/250000)⟩, ⟨48, true, (6063/25000)⟩, ⟨47, true, (76777/500000)⟩, ⟨369, true, (13433/100000)⟩, ⟨279, true, (1411/8000)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 54, [55, 53, 14], ⟨235, true, (362551/1000000)⟩⟩, ⟨.polynomial 104, [56, 17, 7], ⟨239, true, (74973/200000)⟩⟩, ⟨.polynomial 57, [54, 9, 46], ⟨259, true, (2899/8000)⟩⟩, ⟨.polynomial 125, [13, 51, 49], ⟨145, true, (284841/1000000)⟩⟩, ⟨.polynomial 60, [13, 51, 47], ⟨489, true, (18159/50000)⟩⟩, ⟨.polynomial 64, [1], ⟨134, false, (715159/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [48, 58, 64, 25, 29, 5], ⟨357, true, (147487/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [48, 58, 63, 24, 12, 27, 16], ⟨467, true, (197351/1000000)⟩⟩]
def state109 : List Endpoint := [⟨467, true, (197351/1000000)⟩, ⟨357, true, (147487/1000000)⟩, ⟨134, false, (715159/1000000)⟩, ⟨489, true, (18159/50000)⟩, ⟨145, true, (284841/1000000)⟩, ⟨259, true, (2899/8000)⟩, ⟨239, true, (74973/200000)⟩, ⟨235, true, (362551/1000000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [47, 57, 19, 63, 15, 10, 43], ⟨679, true, (132433/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [47, 22, 62, 63, 31, 6], ⟨269, true, (9221/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [46, 1, 57, 2, 32, 0], ⟨279, true, (17641/100000)⟩⟩]
def state110 : List Endpoint := [⟨279, true, (17641/100000)⟩, ⟨269, true, (9221/62500)⟩, ⟨679, true, (132433/1000000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-153987/500000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-365857/500000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-362299/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-362551/1000000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-74973/200000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-732253/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-2899/8000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((715159/1000000),[])]
def factor9 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-18159/50000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-9221/62500),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-147487/1000000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-17641/100000),[])]
def factor16 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-6063/25000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-153987/500000),[])]
def factor31 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation34
def factor34 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor35 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-142099/500000),[])]
def factor36 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-176299/1000000),[])]
def factor37 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor38 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-189697/500000),[])]
def factor39 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[5]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state110, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (365857/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((365857/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (362299/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((362299/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (362551/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((362551/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (74973/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((74973/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (732253/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((732253/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (2899/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((2899/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, false, (715159/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((715159/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (18159/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((18159/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (9221/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((9221/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (147487/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((147487/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (17641/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((17641/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (6063/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((6063/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨28, true, (142099/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((142099/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (176299/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((176299/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (189697/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((189697/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((66037/500000),(202897/500000)), ((143447/1000000),(469263/1000000)), ((316561/500000),(167001/200000)), ((277593/500000),(780393/1000000)), ((277593/500000),(167001/200000)), ((56041/100000),(780393/1000000)), ((71259/250000),(570001/1000000)), ((19127/125000),(2577/8000)), ((369457/1000000),(698353/1000000)), ((129841/200000),(431863/500000)), ((843339/1000000),1), ((10837/50000),(422163/1000000)), ((143447/1000000),(392381/1000000)), ((865213/1000000),1)]

def box0 : Box := [((6217/50000),(460043/1000000)), ((61891/500000),(496847/1000000)), ((295559/500000),(27241/31250)), ((84909/200000),(27241/31250)), ((429371/1000000),(27241/31250)), ((539957/1000000),(43783/50000)), ((262459/1000000),(320869/500000)), ((6217/50000),(91177/200000)), ((253781/1000000),(364597/500000)), ((546803/1000000),(220/251)), ((72937/100000),1), ((36887/250000),(31657/55000)), ((61891/500000),(462887/1000000)), ((404497/500000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(36887/250000)⟩, ⟨1,2,true,(295559/500000)⟩, ⟨2,0,false,(460043/1000000)⟩, ⟨2,5,true,(539957/1000000)⟩, ⟨3,1,false,(509161/1000000)⟩, ⟨4,1,false,(496847/1000000)⟩, ⟨5,12,false,(462887/1000000)⟩, ⟨5,13,true,(404497/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpppmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((6217/50000),(460043/1000000)), ((61891/500000),(496847/1000000)), ((295559/500000),(871577/1000000)), ((84909/200000),(209087/250000)), ((483633/1000000),(27241/31250)), ((539957/1000000),(43783/50000)), ((135659/500000),(641587/1000000)), ((24873/200000),(91177/200000)), ((253781/1000000),(364597/500000)), ((546803/1000000),(220/251)), ((191753/250000),1), ((36887/250000),(232689/500000)), ((61891/500000),(462887/1000000)), ((404497/500000),1)]
def cutGroup1 : List Cut := [⟨6,4,true,(483633/1000000)⟩, ⟨7,2,false,(871577/1000000)⟩, ⟨7,10,true,(191753/250000)⟩, ⟨8,3,false,(209087/250000)⟩, ⟨9,11,false,(232689/500000)⟩, ⟨10,7,true,(24873/200000)⟩, ⟨11,6,false,(641587/1000000)⟩, ⟨12,6,true,(135659/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((24873/200000),(460043/1000000)), ((61891/500000),(496847/1000000)), ((295559/500000),(864983/1000000)), ((84909/200000),(209087/250000)), ((483633/1000000),(871577/1000000)), ((539957/1000000),(43783/50000)), ((135659/500000),(641587/1000000)), ((24873/200000),(185233/500000)), ((9381/31250),(724209/1000000)), ((274687/500000),(875657/1000000)), ((191753/250000),1), ((36887/250000),(232689/500000)), ((61891/500000),(462887/1000000)), ((404497/500000),1)]
def cutGroup2 : List Cut := [⟨13,9,false,(875657/1000000)⟩, ⟨14,8,false,(724209/1000000)⟩, ⟨15,8,true,(9381/31250)⟩, ⟨16,9,true,(274687/500000)⟩, ⟨17,7,false,(185233/500000)⟩, ⟨18,4,false,(871577/1000000)⟩, ⟨19,0,true,(24873/200000)⟩, ⟨20,2,false,(864983/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((1961/15625),(460043/1000000)), ((124161/1000000),(496847/1000000)), ((295559/500000),(864983/1000000)), ((106161/250000),(209087/250000)), ((483633/1000000),(864983/1000000)), ((539957/1000000),(27329/31250)), ((135659/500000),(641587/1000000)), ((24873/200000),(185233/500000)), ((9381/31250),(724209/1000000)), ((274687/500000),(875657/1000000)), ((191753/250000),1), ((101393/500000),(232689/500000)), ((123973/1000000),(462887/1000000)), ((404497/500000),1)]
def cutGroup3 : List Cut := [⟨21,4,false,(864983/1000000)⟩, ⟨22,5,false,(27329/31250)⟩, ⟨23,12,true,(123973/1000000)⟩, ⟨24,1,true,(123973/1000000)⟩, ⟨25,3,true,(106161/250000)⟩, ⟨26,0,true,(1961/15625)⟩, ⟨27,1,true,(124161/1000000)⟩, ⟨0,11,true,(101393/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((1961/15625),(455677/1000000)), ((124161/1000000),(245059/500000)), ((77271/125000),(864983/1000000)), ((88431/200000),(209087/250000)), ((483633/1000000),(864983/1000000)), ((108871/200000),(27329/31250)), ((135659/500000),(641587/1000000)), ((24873/200000),(185233/500000)), ((9381/31250),(724209/1000000)), ((274687/500000),(875657/1000000)), ((191753/250000),1), ((101393/500000),(232689/500000)), ((124161/1000000),(448903/1000000)), ((835851/1000000),1)]
def cutGroup4 : List Cut := [⟨1,2,true,(77271/125000)⟩, ⟨2,0,false,(455677/1000000)⟩, ⟨2,5,true,(108871/200000)⟩, ⟨28,3,true,(88431/200000)⟩, ⟨29,12,true,(124161/1000000)⟩, ⟨4,1,false,(245059/500000)⟩, ⟨5,12,false,(448903/1000000)⟩, ⟨5,13,true,(835851/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((1961/15625),(455677/1000000)), ((124161/1000000),(245059/500000)), ((77271/125000),(853211/1000000)), ((129959/250000),(410331/500000)), ((60729/125000),(864983/1000000)), ((108871/200000),(416143/500000)), ((135659/500000),(641587/1000000)), ((24873/200000),(185233/500000)), ((9381/31250),(724209/1000000)), ((274687/500000),(875657/1000000)), ((821947/1000000),1), ((101393/500000),(55307/125000)), ((124161/1000000),(448903/1000000)), ((835851/1000000),1)]
def cutGroup5 : List Cut := [⟨6,4,true,(60729/125000)⟩, ⟨7,2,false,(853211/1000000)⟩, ⟨7,3,true,(111587/250000)⟩, ⟨7,10,true,(821947/1000000)⟩, ⟨8,3,false,(410331/500000)⟩, ⟨9,3,true,(129959/250000)⟩, ⟨9,11,false,(55307/125000)⟩, ⟨30,5,false,(416143/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((1961/15625),(455677/1000000)), ((124161/1000000),(245059/500000)), ((77271/125000),(853211/1000000)), ((129959/250000),(410331/500000)), ((60729/125000),(864983/1000000)), ((108871/200000),(416143/500000)), ((271697/1000000),(610701/1000000)), ((127563/1000000),(185233/500000)), ((300571/1000000),(716019/1000000)), ((309899/500000),(27327/31250)), ((821947/1000000),1), ((101393/500000),(55307/125000)), ((124161/1000000),(448903/1000000)), ((420661/500000),1)]
def cutGroup6 : List Cut := [⟨30,13,true,(420661/500000)⟩, ⟨10,7,true,(127563/1000000)⟩, ⟨11,6,false,(610701/1000000)⟩, ⟨12,6,true,(271697/1000000)⟩, ⟨13,9,false,(27327/31250)⟩, ⟨14,8,false,(716019/1000000)⟩, ⟨15,8,true,(300571/1000000)⟩, ⟨16,9,true,(309899/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((127563/1000000),(455677/1000000)), ((124161/1000000),(245059/500000)), ((77271/125000),(169897/200000)), ((129959/250000),(410331/500000)), ((60729/125000),(169897/200000)), ((108871/200000),(416143/500000)), ((271697/1000000),(610701/1000000)), ((4521/31250),(71817/200000)), ((317339/1000000),(716019/1000000)), ((309899/500000),(27327/31250)), ((821947/1000000),1), ((101393/500000),(55307/125000)), ((65983/500000),(448903/1000000)), ((420661/500000),1)]
def cutGroup7 : List Cut := [⟨31,8,true,(317339/1000000)⟩, ⟨32,7,true,(4521/31250)⟩, ⟨17,7,false,(71817/200000)⟩, ⟨18,4,false,(853211/1000000)⟩, ⟨19,0,true,(127563/1000000)⟩, ⟨20,2,false,(169897/200000)⟩, ⟨21,4,false,(169897/200000)⟩, ⟨23,12,true,(65983/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((66037/500000),(455677/1000000)), ((8301/62500),(245059/500000)), ((316561/500000),(169897/200000)), ((129959/250000),(410331/500000)), ((129959/250000),(169897/200000)), ((137093/250000),(416143/500000)), ((271697/1000000),(610701/1000000)), ((4521/31250),(71817/200000)), ((317339/1000000),(716019/1000000)), ((309899/500000),(27327/31250)), ((821947/1000000),1), ((10837/50000),(55307/125000)), ((65983/500000),(448903/1000000)), ((420661/500000),1)]
def cutGroup8 : List Cut := [⟨24,1,true,(65983/500000)⟩, ⟨33,4,true,(129959/250000)⟩, ⟨34,5,true,(137093/250000)⟩, ⟨26,0,true,(129613/1000000)⟩, ⟨35,0,true,(66037/500000)⟩, ⟨27,1,true,(8301/62500)⟩, ⟨0,11,true,(10837/50000)⟩, ⟨1,2,true,(316561/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((66037/500000),(202897/500000)), ((8301/62500),(23731/50000)), ((316561/500000),(846007/1000000)), ((129959/250000),(410331/500000)), ((129959/250000),(169897/200000)), ((279283/500000),(416143/500000)), ((271697/1000000),(610701/1000000)), ((4521/31250),(71817/200000)), ((317339/1000000),(716019/1000000)), ((309899/500000),(27327/31250)), ((821947/1000000),1), ((10837/50000),(55307/125000)), ((8301/62500),(392381/1000000)), ((844403/1000000),1)]
def cutGroup9 : List Cut := [⟨2,0,false,(202897/500000)⟩, ⟨2,5,true,(279283/500000)⟩, ⟨29,12,true,(8301/62500)⟩, ⟨3,1,false,(243467/500000)⟩, ⟨4,1,false,(23731/50000)⟩, ⟨5,12,false,(392381/1000000)⟩, ⟨5,13,true,(844403/1000000)⟩, ⟨7,2,false,(846007/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((66037/500000),(202897/500000)), ((8301/62500),(23731/50000)), ((316561/500000),(846007/1000000)), ((277593/500000),(805901/1000000)), ((129959/250000),(169897/200000)), ((279283/500000),(780393/1000000)), ((67983/250000),(570001/1000000)), ((4521/31250),(71817/200000)), ((317339/1000000),(716019/1000000)), ((309899/500000),(27327/31250)), ((843339/1000000),1), ((10837/50000),(422163/1000000)), ((8301/62500),(392381/1000000)), ((865213/1000000),1)]
def cutGroup10 : List Cut := [⟨7,10,true,(843339/1000000)⟩, ⟨8,3,false,(805901/1000000)⟩, ⟨9,3,true,(277593/500000)⟩, ⟨9,11,false,(422163/1000000)⟩, ⟨30,5,false,(780393/1000000)⟩, ⟨30,13,true,(865213/1000000)⟩, ⟨36,6,true,(67983/250000)⟩, ⟨11,6,false,(570001/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((66037/500000),(202897/500000)), ((8301/62500),(23731/50000)), ((316561/500000),(846007/1000000)), ((277593/500000),(805901/1000000)), ((129959/250000),(169897/200000)), ((279283/500000),(780393/1000000)), ((8761/31250),(570001/1000000)), ((19127/125000),(5592/15625)), ((369457/1000000),(698353/1000000)), ((129841/200000),(870233/1000000)), ((843339/1000000),1), ((10837/50000),(422163/1000000)), ((8301/62500),(392381/1000000)), ((865213/1000000),1)]
def cutGroup11 : List Cut := [⟨12,6,true,(8761/31250)⟩, ⟨13,9,false,(870233/1000000)⟩, ⟨14,8,false,(701547/1000000)⟩, ⟨37,8,false,(698353/1000000)⟩, ⟨16,9,true,(129841/200000)⟩, ⟨38,7,false,(5592/15625)⟩, ⟨31,8,true,(369457/1000000)⟩, ⟨32,7,true,(19127/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((66037/500000),(202897/500000)), ((8301/62500),(469263/1000000)), ((316561/500000),(167001/200000)), ((277593/500000),(780393/1000000)), ((129959/250000),(167001/200000)), ((279283/500000),(780393/1000000)), ((71259/250000),(570001/1000000)), ((19127/125000),(2577/8000)), ((369457/1000000),(698353/1000000)), ((129841/200000),(431863/500000)), ((843339/1000000),1), ((10837/50000),(422163/1000000)), ((8301/62500),(392381/1000000)), ((865213/1000000),1)]
def cutGroup12 : List Cut := [⟨17,7,false,(2577/8000)⟩, ⟨39,1,false,(469263/1000000)⟩, ⟨39,6,true,(71259/250000)⟩, ⟨40,9,false,(431863/500000)⟩, ⟨41,3,false,(780393/1000000)⟩, ⟨18,4,false,(846007/1000000)⟩, ⟨20,2,false,(167001/200000)⟩, ⟨21,4,false,(167001/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨23,12,true,(143447/1000000)⟩, ⟨24,1,true,(143447/1000000)⟩, ⟨33,4,true,(277593/500000)⟩, ⟨34,5,true,(56041/100000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmmpppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state110, e.Holds (areaVars W)) :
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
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
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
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
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  exact coordinate_bounds p hbox hs hstate110


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-304032293/1000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((2170276499/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((18191335447/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-134398606573/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-12115415567/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((16223007889/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-123033732307/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-43956954747/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((7298064203/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-14613868791/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-29413414347/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,1,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-68730897933/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-79389263299/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((36434611249/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-1012557989/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-116258111/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,7,8) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-51747097227/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (2,3,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
          [(1,[2]), (-1,[1])] ((345779/500000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨589, false, (112781780029/200000000000)⟩, ⟨489, false, (32325157521/62500000000)⟩, ⟨149, false, (55204974793/125000000000)⟩, ⟨148, false, (563653/1000000)⟩, ⟨145, false, (11098801653/25000000000)⟩, ⟨389, false, (22944026681/40000000000)⟩, ⟨139, false, (1834231513/3125000000)⟩, ⟨138, false, (27679485297/50000000000)⟩, ⟨358, false, (24986230973/62500000000)⟩, ⟨135, false, (167001/200000)⟩, ⟨349, false, (29960677691/40000000000)⟩, ⟨289, false, (856553/1000000)⟩, ⟨129, false, (21308877919/50000000000)⟩, ⟨128, false, (72900598119/100000000000)⟩, ⟨259, false, (345779/500000)⟩, ⟨258, false, (38365634457/50000000000)⟩, ⟨125, false, (377342748303/500000000000)⟩, ⟨249, false, (856553/1000000)⟩, ⟨124, false, (780393/1000000)⟩, ⟨245, false, (313980635773/500000000000)⟩, ⟨123, false, (269843511147/500000000000)⟩, ⟨235, false, (345779/500000)⟩, ⟨58, false, (205230155531/250000000000)⟩, ⟨49, false, (100903981617/125000000000)⟩, ⟨48, false, (563653/1000000)⟩, ⟨14, false, (648319/1000000)⟩, ⟨45, false, (39563758823/62500000000)⟩, ⟨39, false, (12133529341/15625000000)⟩, ⟨38, false, (83892439369/200000000000)⟩, ⟨13, false, (108269921319/200000000000)⟩, ⟨35, false, (167001/200000)⟩, ⟨34, false, (143717207599/200000000000)⟩, ⟨28, false, (413475366047/1000000000000)⟩, ⟨25, false, (154419727287/250000000000)⟩, ⟨24, false, (581579450537/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (11816628661/125000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (79389263299/500000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (170042719053/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35768830697/62500000000)⟩, ⟨349, true, (388494466999/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13901198347/25000000000)⟩, ⟨345, true, (32999/200000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (124112209211/1000000000000)⟩, ⟨127, true, (43956954747/200000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69744821261/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (95255768863/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (487448896989/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨45, true, (56282792401/200000000000)⟩, ⟨39, true, (87269552009/250000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (24997219729/62500000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (196762487/1600000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (112781780029/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((112781780029/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (32325157521/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((32325157521/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (55204974793/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((55204974793/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (563653/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((563653/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (11098801653/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((11098801653/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (22944026681/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((22944026681/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (1834231513/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((1834231513/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (27679485297/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((27679485297/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (24986230973/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((24986230973/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (167001/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((167001/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (29960677691/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((29960677691/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (856553/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((856553/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (21308877919/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((21308877919/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (72900598119/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((72900598119/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (345779/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((345779/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (38365634457/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((38365634457/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (377342748303/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((377342748303/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (856553/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((856553/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (780393/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((780393/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (313980635773/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((313980635773/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (269843511147/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((269843511147/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (345779/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((345779/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (205230155531/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((205230155531/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (100903981617/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((100903981617/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (563653/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((563653/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (648319/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((648319/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (39563758823/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((39563758823/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (12133529341/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((12133529341/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (83892439369/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((83892439369/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (108269921319/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((108269921319/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (167001/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((167001/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (143717207599/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((143717207599/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (413475366047/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((413475366047/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (154419727287/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((154419727287/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (581579450537/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((581579450537/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,6,7) true (11816628661/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 7 false
              [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8])] ((-11816628661/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (79389263299/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-79389263299/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (170042719053/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-170042719053/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (35768830697/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-35768830697/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (388494466999/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-388494466999/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (13901198347/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-13901198347/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (32999/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-32999/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (124112209211/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-124112209211/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (43956954747/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-43956954747/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (69744821261/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-69744821261/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (95255768863/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-95255768863/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (487448896989/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-487448896989/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (56282792401/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-56282792401/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (87269552009/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-87269552009/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (24997219729/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-24997219729/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (196762487/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-196762487/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(-1,[36, 89]), (1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨2,0,4,8,9⟩
def clause : Clause := [[(1,[24, 289]), (-1,[28, 249]), (-1,[29, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨9,0,4,1,8⟩
def clause : Clause := [[(1,[49, 189]), (-1,[19, 489]), (-1,[89, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 1 2 6 7 8
def clause : Clause := [[(-1,[267, 138]), (1,[678, 123]), (-1,[278, 136]), (-1,[268, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.supportPent (6,3,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (-1,[17, 379]), (1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨9,2,4,1,8⟩
def clause : Clause := [[(1,[249, 189]), (-1,[129, 489]), (-1,[289, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [[(-1,[348, 69]), (-1,[489, 36]), (1,[389, 46]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 7 3 4 8 9
def clause : Clause := [[(-1,[348, 79]), (-1,[489, 37]), (-1,[389, 47]), (1,[349, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 2 4 0 3 1 9
def clause : Clause := [[(-1,[13, 249]), (-1,[139, 24]), (-1,[19, 234]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 2 6 3 4 8 9
def clause : Clause := [[(-1,[348, 269]), (-1,[489, 236]), (-1,[389, 246]), (1,[349, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 3 5 0 4 1 9
def clause : Clause := [[(-1,[14, 359]), (-1,[149, 35]), (-1,[19, 345]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 3 6 0 1 7 8
def clause : Clause := [[(-1,[17, 368]), (-1,[178, 36]), (-1,[78, 136]), (1,[18, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 4 1 0 3 8 9
def clause : Clause := [[(-1,[38, 149]), (-1,[389, 14]), (1,[89, 134]), (-1,[39, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 7 9 0 3 4 8
def clause : Clause := [[(-1,[34, 789]), (-1,[348, 79]), (1,[48, 379]), (-1,[38, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(1,[368]), (-1,[389]), (-1,[369]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def terms : SignedPoly := [((-2697/5000),[]), (1,[(0,2,8)]), (1,[(0,8,5)]), (-1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C128

namespace C129
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C129

namespace C130
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C130

namespace C131
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (-1,[14, 247]), (1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨4,2,3,7,9⟩
def clause : Clause := [[(-1,[234, 479]), (-1,[247, 349]), (1,[249, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(-1,[36, 569]), (-1,[56, 369]), (1,[69, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(1,[46, 689]), (-1,[68, 469]), (-1,[69, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨6,3,4,8,9⟩
def clause : Clause := [[(1,[346, 689]), (-1,[368, 469]), (-1,[369, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨7,0,2,8,9⟩
def clause : Clause := [[(-1,[27, 789]), (1,[78, 279]), (-1,[79, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [[(-1,[57, 167]), (-1,[17, 567]), (1,[67, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (1,[67, 579]), (-1,[79, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 0 6 3 4 7 8
def clause : Clause := [[(-1,[347, 68]), (-1,[478, 36]), (1,[378, 46]), (-1,[348, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 0 8 2 4 6 7
def clause : Clause := [[(-1,[246, 78]), (1,[467, 28]), (-1,[267, 48]), (-1,[247, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 3 7 0 4 1 9
def clause : Clause := [[(-1,[14, 379]), (-1,[149, 37]), (-1,[19, 347]), (1,[49, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 4 7 0 1 6 9
def clause : Clause := [[(-1,[16, 479]), (1,[169, 47]), (-1,[69, 147]), (-1,[19, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 5 7 4 1 6 8
def clause : Clause := [[(1,[146, 578]), (-1,[168, 457]), (-1,[468, 157]), (-1,[148, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 6 9 0 3 4 8
def clause : Clause := [[(1,[34, 689]), (-1,[348, 69]), (-1,[48, 369]), (-1,[38, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 7 9 4 1 6 8
def clause : Clause := [[(-1,[146, 789]), (-1,[168, 479]), (-1,[468, 179]), (1,[148, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(1,[78]), (-1,[89]), (1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(1,[278]), (-1,[289]), (1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (-1,[(0,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C175

namespace C176
def rel : Relation := Relation.supportPent (4,8,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C176

namespace C177
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(1,[13, 367]), (-1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.plucker ⟨3,0,1,7,8⟩
def clause : Clause := [[(-1,[13, 378]), (1,[37, 138]), (-1,[38, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.plucker ⟨1,0,3,7,8⟩
def clause : Clause := [[(-1,[13, 178]), (-1,[17, 138]), (1,[18, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [[(1,[134, 189]), (-1,[138, 149]), (-1,[139, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [[(1,[46, 168]), (-1,[16, 468]), (-1,[68, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(-1,[46, 169]), (-1,[16, 469]), (1,[69, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (-1,[136, 469]), (1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.plucker ⟨7,0,2,1,8⟩
def clause : Clause := [[(-1,[27, 178]), (-1,[17, 278]), (1,[78, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(-1,[127, 789]), (-1,[278, 179]), (1,[279, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.six 0 5 3 4 8 9
def clause : Clause := [[(-1,[348, 59]), (-1,[489, 35]), (-1,[389, 45]), (1,[349, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [[(1,[134, 67]), (-1,[147, 36]), (-1,[137, 46]), (-1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.six 0 6 3 1 7 8
def clause : Clause := [[(-1,[137, 68]), (-1,[178, 36]), (-1,[378, 16]), (1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C192

namespace C193
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C193

namespace C194
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C194

namespace C195
def rel : Relation := Relation.six 0 8 3 4 1 9
def clause : Clause := [[(1,[134, 89]), (-1,[149, 38]), (-1,[139, 48]), (-1,[349, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C195

namespace C196
def rel : Relation := Relation.six 2 4 0 7 8 9
def clause : Clause := [[(1,[78, 249]), (-1,[789, 24]), (-1,[89, 247]), (-1,[79, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C196

namespace C197
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(-1,[47, 138]), (-1,[478, 13]), (1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C197

namespace C198
def rel : Relation := Relation.six 3 1 0 4 8 9
def clause : Clause := [[(-1,[48, 139]), (-1,[489, 13]), (1,[89, 134]), (-1,[49, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C198

namespace C199
def rel : Relation := Relation.six 3 1 4 6 8 9
def clause : Clause := [[(-1,[468, 139]), (1,[689, 134]), (-1,[489, 136]), (-1,[469, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C199

namespace C200
def rel : Relation := Relation.six 3 6 0 4 7 8
def clause : Clause := [[(-1,[47, 368]), (-1,[478, 36]), (1,[78, 346]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C200

namespace C201
def rel : Relation := Relation.six 3 6 0 1 7 9
def clause : Clause := [[(1,[17, 369]), (-1,[179, 36]), (-1,[79, 136]), (-1,[19, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C201

namespace C202
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C202

namespace C203
def rel : Relation := Relation.six 3 6 4 7 8 9
def clause : Clause := [[(-1,[478, 369]), (-1,[789, 346]), (1,[489, 367]), (-1,[479, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C203

namespace C204
def rel : Relation := Relation.six 3 7 0 1 8 9
def clause : Clause := [[(-1,[18, 379]), (-1,[189, 37]), (1,[89, 137]), (-1,[19, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C204

namespace C205
def rel : Relation := Relation.six 3 9 0 4 1 6
def clause : Clause := [[(-1,[14, 369]), (1,[146, 39]), (-1,[16, 349]), (-1,[46, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C205

namespace C206
def rel : Relation := Relation.six 4 6 0 1 7 8
def clause : Clause := [[(-1,[17, 468]), (-1,[178, 46]), (1,[78, 146]), (-1,[18, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C206

namespace C207
def rel : Relation := Relation.six 4 7 0 1 8 9
def clause : Clause := [[(-1,[18, 479]), (1,[189, 47]), (-1,[89, 147]), (-1,[19, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C207

namespace C208
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C208

namespace C209
def rel : Relation := Relation.six 1 6 0 3 4 9
def clause : Clause := [[(-1,[34, 169]), (-1,[349, 16]), (-1,[49, 136]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C209

namespace C210
def rel : Relation := Relation.six 1 6 0 3 7 8
def clause : Clause := [[(1,[37, 168]), (-1,[378, 16]), (-1,[78, 136]), (-1,[38, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C210

namespace C211
def rel : Relation := Relation.six 1 6 0 4 7 8
def clause : Clause := [[(-1,[47, 168]), (-1,[478, 16]), (1,[78, 146]), (-1,[48, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C211

namespace C212
def rel : Relation := Relation.six 1 6 4 7 8 9
def clause : Clause := [[(-1,[478, 169]), (-1,[789, 146]), (1,[489, 167]), (-1,[479, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C212

namespace C213
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C213

namespace C214
def rel : Relation := Relation.six 1 7 4 6 8 9
def clause : Clause := [[(-1,[468, 179]), (-1,[689, 147]), (-1,[489, 167]), (1,[469, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C214

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause, C201.clause, C202.clause, C203.clause, C204.clause, C205.clause, C206.clause, C207.clause, C208.clause, C209.clause, C210.clause, C211.clause, C212.clause, C213.clause, C214.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C1.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C1.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,3,8,7,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C70.terms (by
      have h := p.upper_area.1
      norm_num [C70.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    signed_clause hs C128.terms (by
      have hSpread := p.quad_spread (i := 5) (j := 0) (k := 1) (l := 3) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 5) (b := 0)
          (c := 2) (d := 8) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 8) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 8) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,8,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,8,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (5,2,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (5,2,7)) (sg := false) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := neg_le_abs (sarea (W 8) (W 6) (W 7)-sarea (W 0) (W 6) (W 7))
      norm_num [C128.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C130.terms (by
      have h := p.upper_area.2
      norm_num [C130.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel false (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel false (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    signed_clause hs C175.terms (by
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
      norm_num [C175.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,6,1) false (by decide +kernel) (by decide +kernel),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel false (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel true (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel true (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel true (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel true (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel false (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel true (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel false (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel true (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel false (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel true (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel true (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel true (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel true (by decide) (by decide +kernel)),
    (by rw [← C192.index_eq]; exact equation_clause hs C192.rel true (by decide) (by decide +kernel)),
    (by rw [← C193.index_eq]; exact equation_clause hs C193.rel false (by decide) (by decide +kernel)),
    (by rw [← C194.index_eq]; exact equation_clause hs C194.rel false (by decide) (by decide +kernel)),
    (by rw [← C195.index_eq]; exact equation_clause hs C195.rel true (by decide) (by decide +kernel)),
    (by rw [← C196.index_eq]; exact equation_clause hs C196.rel false (by decide) (by decide +kernel)),
    (by rw [← C197.index_eq]; exact equation_clause hs C197.rel true (by decide) (by decide +kernel)),
    (by rw [← C198.index_eq]; exact equation_clause hs C198.rel false (by decide) (by decide +kernel)),
    (by rw [← C199.index_eq]; exact equation_clause hs C199.rel true (by decide) (by decide +kernel)),
    (by rw [← C200.index_eq]; exact equation_clause hs C200.rel true (by decide) (by decide +kernel)),
    (by rw [← C201.index_eq]; exact equation_clause hs C201.rel true (by decide) (by decide +kernel)),
    (by rw [← C202.index_eq]; exact equation_clause hs C202.rel true (by decide) (by decide +kernel)),
    (by rw [← C203.index_eq]; exact equation_clause hs C203.rel true (by decide) (by decide +kernel)),
    (by rw [← C204.index_eq]; exact equation_clause hs C204.rel true (by decide) (by decide +kernel)),
    (by rw [← C205.index_eq]; exact equation_clause hs C205.rel false (by decide) (by decide +kernel)),
    (by rw [← C206.index_eq]; exact equation_clause hs C206.rel true (by decide) (by decide +kernel)),
    (by rw [← C207.index_eq]; exact equation_clause hs C207.rel false (by decide) (by decide +kernel)),
    (by rw [← C208.index_eq]; exact equation_clause hs C208.rel true (by decide) (by decide +kernel)),
    (by rw [← C209.index_eq]; exact equation_clause hs C209.rel false (by decide) (by decide +kernel)),
    (by rw [← C210.index_eq]; exact equation_clause hs C210.rel true (by decide) (by decide +kernel)),
    (by rw [← C211.index_eq]; exact equation_clause hs C211.rel false (by decide) (by decide +kernel)),
    (by rw [← C212.index_eq]; exact equation_clause hs C212.rel false (by decide) (by decide +kernel)),
    (by rw [← C213.index_eq]; exact equation_clause hs C213.rel false (by decide) (by decide +kernel)),
    (by rw [← C214.index_eq]; exact equation_clause hs C214.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [30, 40], ⟨367, false, (47031/200000)⟩⟩, ⟨.polynomial 1, [18, 58], ⟨679, false, (256703/1000000)⟩⟩, ⟨.polynomial 2, [87, 77, 63], ⟨25, true, (19311/62500)⟩⟩, ⟨.polynomial 2, [36, 78, 64], ⟨27, false, (431679/1000000)⟩⟩, ⟨.polynomial 3, [34, 84, 80], ⟨356, false, (92601/200000)⟩⟩, ⟨.polynomial 4, [33, 85, 77], ⟨368, false, (233463/1000000)⟩⟩, ⟨.polynomial 5, [72, 68, 54], ⟨245, true, (178021/500000)⟩⟩, ⟨.polynomial 5, [26, 73, 69], ⟨456, false, (220981/500000)⟩⟩]
def state0 : List Endpoint := [⟨456, false, (220981/500000)⟩, ⟨245, true, (178021/500000)⟩, ⟨368, false, (233463/1000000)⟩, ⟨356, false, (92601/200000)⟩, ⟨27, false, (431679/1000000)⟩, ⟨25, true, (19311/62500)⟩, ⟨679, false, (256703/1000000)⟩, ⟨367, false, (47031/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [69, 67, 50], ⟨125, true, (50723/125000)⟩⟩, ⟨.polynomial 7, [71, 65, 48], ⟨258, true, (172389/500000)⟩⟩, ⟨.polynomial 8, [11, 54, 45], ⟨478, false, (331203/1000000)⟩⟩, ⟨.polynomial 9, [53, 51, 48], ⟨156, true, (280533/1000000)⟩⟩, ⟨.polynomial 10, [92, 83, 90, 84, 40], ⟨69, true, (10117/62500)⟩⟩, ⟨.polynomial 11, [101, 71, 100, 76, 31], ⟨29, true, (31769/250000)⟩⟩, ⟨.polynomial 12, [98, 77, 0, 78, 48], ⟨289, true, (353251/1000000)⟩⟩, ⟨.polynomial 13, [82, 77, 81, 6, 34], ⟨126, true, (17841/125000)⟩⟩]
def state1 : List Endpoint := [⟨126, true, (17841/125000)⟩, ⟨289, true, (353251/1000000)⟩, ⟨29, true, (31769/250000)⟩, ⟨69, true, (10117/62500)⟩, ⟨156, true, (280533/1000000)⟩, ⟨478, false, (331203/1000000)⟩, ⟨258, true, (172389/500000)⟩, ⟨125, true, (50723/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [82, 76, 79, 78, 35], ⟨269, true, (144099/1000000)⟩⟩, ⟨.polynomial 15, [99, 69, 96, 71, 48], ⟨358, true, (153879/1000000)⟩⟩, ⟨.polynomial 16, [101, 67, 98, 71, 47], ⟨346, true, (82117/500000)⟩⟩, ⟨.polynomial 17, [100, 71, 98, 72, 50], ⟨138, true, (63/250)⟩⟩, ⟨.polynomial 18, [102, 69, 100, 70, 49], ⟨356, true, (217541/1000000)⟩⟩, ⟨.polynomial 19, [91, 73, 89, 74, 28], ⟨234, true, (140283/1000000)⟩⟩, ⟨.polynomial 20, [0, 65, 85, 74, 32], ⟨248, true, (69211/500000)⟩⟩, ⟨.polynomial 21, [76, 67, 74, 69, 25], ⟨347, true, (1989/10000)⟩⟩]
def state2 : List Endpoint := [⟨347, true, (1989/10000)⟩, ⟨248, true, (69211/500000)⟩, ⟨234, true, (140283/1000000)⟩, ⟨356, true, (217541/1000000)⟩, ⟨138, true, (63/250)⟩, ⟨346, true, (82117/500000)⟩, ⟨358, true, (153879/1000000)⟩, ⟨269, true, (144099/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [77, 67, 76, 69, 34], ⟨148, true, (120881/500000)⟩⟩, ⟨.polynomial 23, [102, 86, 100, 18, 58], ⟨457, true, (95977/1000000)⟩⟩, ⟨.polynomial 24, [107, 71, 99, 79, 32], ⟨14, true, (220721/1000000)⟩⟩, ⟨.polynomial 24, [108, 72, 100, 80, 52], ⟨139, true, (199829/1000000)⟩⟩, ⟨.polynomial 25, [109, 69, 101, 78, 34], ⟨15, true, (33721/250000)⟩⟩, ⟨.polynomial 26, [82, 71, 79, 75, 33], ⟨137, true, (14773/62500)⟩⟩, ⟨.polynomial 27, [110, 18, 106, 79, 25], ⟨16, true, (28097/250000)⟩⟩, ⟨.polynomial 28, [110, 74, 102, 83, 36], ⟨48, true, (98741/500000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (98741/500000)⟩, ⟨16, true, (28097/250000)⟩, ⟨137, true, (14773/62500)⟩, ⟨15, true, (33721/250000)⟩, ⟨139, true, (199829/1000000)⟩, ⟨14, true, (220721/1000000)⟩, ⟨457, true, (95977/1000000)⟩, ⟨148, true, (120881/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 28, [111, 75, 103, 84, 56], ⟨389, true, (200967/1000000)⟩⟩, ⟨.polynomial 29, [106, 76, 104, 78, 56], ⟨189, true, (81917/500000)⟩⟩, ⟨.polynomial 30, [97, 69, 19, 78, 35], ⟨279, true, (188309/1000000)⟩⟩, ⟨.polynomial 31, [88, 111, 84, 112, 16, 6, 65], ⟨146, true, (15229/62500)⟩⟩, ⟨.polynomial 32, [89, 108, 11, 116, 88, 5, 43], ⟨46, true, (38227/250000)⟩⟩, ⟨.polynomial 33, [109, 100, 108, 103, 24, 14, 71], ⟨689, true, (210433/1000000)⟩⟩, ⟨.polynomial 34, [119, 100, 87, 35, 118, 29, 59], ⟨16, true, (133639/1000000)⟩⟩, ⟨.polynomial 35, [74, 32, 82, 100, 83, 29, 53], ⟨478, true, (26353/200000)⟩⟩]
def state4 : List Endpoint := [⟨478, true, (26353/200000)⟩, ⟨16, true, (133639/1000000)⟩, ⟨689, true, (210433/1000000)⟩, ⟨46, true, (38227/250000)⟩, ⟨146, true, (15229/62500)⟩, ⟨279, true, (188309/1000000)⟩, ⟨189, true, (81917/500000)⟩, ⟨389, true, (200967/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 36, [33, 89, 102, 93, 106, 90, 60], ⟨456, true, (255793/1000000)⟩⟩, ⟨.polynomial 37, [107, 11, 98, 94, 106, 90, 61], ⟨467, true, (46157/250000)⟩⟩, ⟨.polynomial 38, [104, 22, 98, 92, 32, 91, 62], ⟨568, true, (100729/500000)⟩⟩, ⟨.polynomial 39, [100, 23, 98, 92, 99, 13, 63], ⟨678, true, (66117/500000)⟩⟩, ⟨.polynomial 40, [89, 113, 102, 25, 107, 93, 62], ⟨369, true, (17759/125000)⟩⟩, ⟨.polynomial 41, [42, 91, 106, 18, 120, 112, 49], ⟨27, true, (56961/250000)⟩⟩, ⟨.polynomial 42, [122, 92, 86, 19, 121, 10, 50], ⟨67, true, (6229/40000)⟩⟩, ⟨.polynomial 43, [129, 93, 18, 23, 128, 21, 56], ⟨47, true, (141493/1000000)⟩⟩]
def state5 : List Endpoint := [⟨47, true, (141493/1000000)⟩, ⟨67, true, (6229/40000)⟩, ⟨27, true, (56961/250000)⟩, ⟨369, true, (17759/125000)⟩, ⟨678, true, (66117/500000)⟩, ⟨568, true, (100729/500000)⟩, ⟨467, true, (46157/250000)⟩, ⟨456, true, (255793/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨47, true, (141493/1000000)⟩, ⟨67, true, (6229/40000)⟩, ⟨27, true, (56961/250000)⟩, ⟨369, true, (17759/125000)⟩, ⟨678, true, (66117/500000)⟩, ⟨568, true, (100729/500000)⟩, ⟨467, true, (46157/250000)⟩, ⟨456, true, (255793/1000000)⟩, ⟨478, true, (26353/200000)⟩, ⟨16, true, (133639/1000000)⟩, ⟨689, true, (210433/1000000)⟩, ⟨46, true, (38227/250000)⟩, ⟨279, true, (188309/1000000)⟩, ⟨189, true, (81917/500000)⟩, ⟨389, true, (200967/1000000)⟩, ⟨48, true, (98741/500000)⟩, ⟨15, true, (33721/250000)⟩, ⟨139, true, (199829/1000000)⟩, ⟨14, true, (220721/1000000)⟩, ⟨457, true, (95977/1000000)⟩, ⟨148, true, (120881/500000)⟩, ⟨248, true, (69211/500000)⟩, ⟨356, true, (217541/1000000)⟩, ⟨138, true, (63/250)⟩, ⟨346, true, (82117/500000)⟩, ⟨358, true, (153879/1000000)⟩, ⟨269, true, (144099/1000000)⟩, ⟨126, true, (17841/125000)⟩, ⟨69, true, (10117/62500)⟩, ⟨156, true, (280533/1000000)⟩, ⟨478, false, (331203/1000000)⟩, ⟨456, false, (220981/500000)⟩, ⟨368, false, (233463/1000000)⟩, ⟨27, false, (431679/1000000)⟩, ⟨679, false, (256703/1000000)⟩, ⟨367, false, (47031/200000)⟩, ⟨589, false, (112781780029/200000000000)⟩, ⟨489, false, (32325157521/62500000000)⟩, ⟨149, false, (55204974793/125000000000)⟩, ⟨148, false, (563653/1000000)⟩, ⟨145, false, (11098801653/25000000000)⟩, ⟨139, false, (1834231513/3125000000)⟩, ⟨138, false, (27679485297/50000000000)⟩, ⟨358, false, (24986230973/62500000000)⟩, ⟨135, false, (167001/200000)⟩, ⟨349, false, (29960677691/40000000000)⟩, ⟨289, false, (856553/1000000)⟩, ⟨129, false, (21308877919/50000000000)⟩, ⟨128, false, (72900598119/100000000000)⟩, ⟨258, false, (38365634457/50000000000)⟩, ⟨125, false, (377342748303/500000000000)⟩, ⟨249, false, (856553/1000000)⟩, ⟨124, false, (780393/1000000)⟩, ⟨245, false, (313980635773/500000000000)⟩, ⟨123, false, (269843511147/500000000000)⟩, ⟨58, false, (205230155531/250000000000)⟩, ⟨49, false, (100903981617/125000000000)⟩, ⟨14, false, (648319/1000000)⟩, ⟨45, false, (39563758823/62500000000)⟩, ⟨39, false, (12133529341/15625000000)⟩, ⟨38, false, (83892439369/200000000000)⟩, ⟨13, false, (108269921319/200000000000)⟩, ⟨35, false, (167001/200000)⟩, ⟨34, false, (143717207599/200000000000)⟩, ⟨28, false, (413475366047/1000000000000)⟩, ⟨25, false, (154419727287/250000000000)⟩, ⟨24, false, (581579450537/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35768830697/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13901198347/25000000000)⟩, ⟨345, true, (32999/200000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (124112209211/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69744821261/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (487448896989/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31, 32, 35, 36, 37, 40, 42, 44, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 88, 89, 90, 92, 93, 94, 95, 97, 98, 100, 101, 102, 103, 104, 105, 106, 109, 110, 111, 114, 115, 116, 117, 120, 121, 122, 123, 127, 128, 130, 134, 135] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 44, [25, 9, 95, 77, 97, 29, 62], ⟨168, true, (43163/250000)⟩⟩, ⟨.polynomial 45, [91, 68, 75, 83, 86, 9, 52], ⟨178, true, (170549/1000000)⟩⟩, ⟨.polynomial 46, [82, 69, 25, 75, 81, 70, 41], ⟨379, true, (37167/250000)⟩⟩, ⟨.polynomial 47, [103, 14, 92], ⟨24, true, (84727/250000)⟩⟩, ⟨.polynomial 48, [6, 100, 90], ⟨25, true, (103461/250000)⟩⟩, ⟨.polynomial 49, [103, 16, 29], ⟨34, true, (205071/500000)⟩⟩, ⟨.polynomial 50, [68, 104, 28], ⟨56, false, (32779/62500)⟩⟩, ⟨.polynomial 51, [105, 16, 84], ⟨13, true, (319639/1000000)⟩⟩]
def state6 : List Endpoint := [⟨13, true, (319639/1000000)⟩, ⟨56, false, (32779/62500)⟩, ⟨34, true, (205071/500000)⟩, ⟨25, true, (103461/250000)⟩, ⟨24, true, (84727/250000)⟩, ⟨379, true, (37167/250000)⟩, ⟨178, true, (170549/1000000)⟩, ⟨168, true, (43163/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 52, [106, 36, 11], ⟨39, true, (24809/62500)⟩⟩, ⟨.polynomial 53, [9, 105, 28], ⟨45, true, (33047/100000)⟩⟩, ⟨.polynomial 54, [106, 11, 80], ⟨56, true, (13669/40000)⟩⟩, ⟨.polynomial 55, [103, 98, 33], ⟨235, true, (403541/1000000)⟩⟩, ⟨.polynomial 56, [104, 38, 15], ⟨239, true, (379171/1000000)⟩⟩, ⟨.polynomial 57, [102, 100, 20], ⟨245, true, (441793/1000000)⟩⟩, ⟨.polynomial 58, [103, 98, 20], ⟨247, true, (92657/250000)⟩⟩, ⟨.polynomial 59, [102, 98, 20], ⟨258, true, (193729/500000)⟩⟩]
def state7 : List Endpoint := [⟨258, true, (193729/500000)⟩, ⟨247, true, (92657/250000)⟩, ⟨245, true, (441793/1000000)⟩, ⟨239, true, (379171/1000000)⟩, ⟨235, true, (403541/1000000)⟩, ⟨56, true, (13669/40000)⟩, ⟨45, true, (33047/100000)⟩, ⟨39, true, (24809/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 60, [102, 28, 85], ⟨259, true, (374309/1000000)⟩⟩, ⟨.polynomial 61, [44, 100, 16], ⟨128, true, (20419/50000)⟩⟩, ⟨.polynomial 62, [102, 101, 22], ⟨278, true, (159117/500000)⟩⟩, ⟨.polynomial 63, [102, 45, 29], ⟨289, true, (111883/250000)⟩⟩, ⟨.polynomial 64, [39, 95, 92], ⟨145, true, (281977/1000000)⟩⟩, ⟨.polynomial 65, [29, 94, 88], ⟨489, true, (63553/200000)⟩⟩, ⟨.polynomial 66, [7, 88], ⟨47, true, (39981/250000)⟩⟩, ⟨.polynomial 67, [6, 88], ⟨59, true, (9269/62500)⟩⟩]
def state8 : List Endpoint := [⟨59, true, (9269/62500)⟩, ⟨47, true, (39981/250000)⟩, ⟨489, true, (63553/200000)⟩, ⟨145, true, (281977/1000000)⟩, ⟨289, true, (111883/250000)⟩, ⟨278, true, (159117/500000)⟩, ⟨128, true, (20419/50000)⟩, ⟨259, true, (374309/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 68, [12, 77], ⟨234, true, (15583/100000)⟩⟩, ⟨.polynomial 69, [60, 59], ⟨369, false, (31393/100000)⟩⟩, ⟨.polynomial 70, [5], ⟨134, false, (718023/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [93, 116, 38, 127, 124, 118, 106], ⟨368, true, (122743/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [93, 114, 124, 30, 94, 81], ⟨247, false, (52643/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [94, 115, 125, 31, 128, 17], ⟨357, true, (165249/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [95, 116, 126, 32, 20, 16], ⟨457, true, (58137/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [96, 117, 127, 33, 126, 15], ⟨578, true, (131729/1000000)⟩⟩]
def state9 : List Endpoint := [⟨578, true, (131729/1000000)⟩, ⟨457, true, (58137/500000)⟩, ⟨357, true, (165249/1000000)⟩, ⟨247, false, (52643/100000)⟩, ⟨368, true, (122743/1000000)⟩, ⟨134, false, (718023/1000000)⟩, ⟨369, false, (31393/100000)⟩, ⟨234, true, (15583/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [96, 115, 125, 132, 50, 122, 52], ⟨146, true, (60261/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [97, 116, 126, 133, 10, 18, 41], ⟨467, true, (11989/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [96, 56, 23, 132, 26, 50], ⟨16, true, (72917/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [97, 57, 24, 133, 26, 11], ⟨69, true, (89483/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [98, 58, 25, 134, 98], ⟨356, false, (10007/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [98, 114, 2, 135, 31, 117], ⟨346, true, (5187/31250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [97, 41, 2, 136, 53, 117, 16], ⟨468, true, (139033/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [97, 8, 135, 16, 133, 113, 110], ⟨179, true, (60163/500000)⟩⟩]
def state10 : List Endpoint := [⟨179, true, (60163/500000)⟩, ⟨468, true, (139033/1000000)⟩, ⟨346, true, (5187/31250)⟩, ⟨356, false, (10007/25000)⟩, ⟨69, true, (89483/500000)⟩, ⟨16, true, (72917/500000)⟩, ⟨467, true, (11989/62500)⟩, ⟨146, true, (60261/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [33, 110, 41, 136, 98, 51], ⟨47, false, (381407/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [34, 111, 42, 137, 35, 122, 3], ⟨347, true, (652/3125)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [35, 112, 43, 138, 34, 86, 119], ⟨137, false, (232851/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [36, 113, 44, 139, 140, 68, 15], ⟨378, true, (9981/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [98, 121, 71, 136, 25, 0, 42], ⟨678, true, (37777/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [99, 122, 72, 137, 57, 42, 5], ⟨679, true, (8721/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [100, 123, 73, 138, 26, 60, 59], ⟨689, true, (222541/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [100, 54, 134, 136, 43, 42], ⟨26, true, (111481/1000000)⟩⟩]
def state11 : List Endpoint := [⟨26, true, (111481/1000000)⟩, ⟨689, true, (222541/1000000)⟩, ⟨679, true, (8721/62500)⟩, ⟨678, true, (37777/200000)⟩, ⟨378, true, (9981/62500)⟩, ⟨137, false, (232851/500000)⟩, ⟨347, true, (652/3125)⟩, ⟨47, false, (381407/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨26, true, (111481/1000000)⟩, ⟨689, true, (222541/1000000)⟩, ⟨679, true, (8721/62500)⟩, ⟨678, true, (37777/200000)⟩, ⟨137, false, (232851/500000)⟩, ⟨347, true, (652/3125)⟩, ⟨47, false, (381407/1000000)⟩, ⟨179, true, (60163/500000)⟩, ⟨468, true, (139033/1000000)⟩, ⟨346, true, (5187/31250)⟩, ⟨356, false, (10007/25000)⟩, ⟨16, true, (72917/500000)⟩, ⟨467, true, (11989/62500)⟩, ⟨146, true, (60261/200000)⟩, ⟨578, true, (131729/1000000)⟩, ⟨457, true, (58137/500000)⟩, ⟨357, true, (165249/1000000)⟩, ⟨247, false, (52643/100000)⟩, ⟨368, true, (122743/1000000)⟩, ⟨134, false, (718023/1000000)⟩, ⟨369, false, (31393/100000)⟩, ⟨234, true, (15583/100000)⟩, ⟨59, true, (9269/62500)⟩, ⟨47, true, (39981/250000)⟩, ⟨489, true, (63553/200000)⟩, ⟨289, true, (111883/250000)⟩, ⟨128, true, (20419/50000)⟩, ⟨259, true, (374309/1000000)⟩, ⟨247, true, (92657/250000)⟩, ⟨245, true, (441793/1000000)⟩, ⟨239, true, (379171/1000000)⟩, ⟨235, true, (403541/1000000)⟩, ⟨56, true, (13669/40000)⟩, ⟨13, true, (319639/1000000)⟩, ⟨25, true, (103461/250000)⟩, ⟨379, true, (37167/250000)⟩, ⟨168, true, (43163/250000)⟩, ⟨369, true, (17759/125000)⟩, ⟨456, true, (255793/1000000)⟩, ⟨46, true, (38227/250000)⟩, ⟨279, true, (188309/1000000)⟩, ⟨139, true, (199829/1000000)⟩, ⟨14, true, (220721/1000000)⟩, ⟨248, true, (69211/500000)⟩, ⟨356, true, (217541/1000000)⟩, ⟨138, true, (63/250)⟩, ⟨478, false, (331203/1000000)⟩, ⟨456, false, (220981/500000)⟩, ⟨368, false, (233463/1000000)⟩, ⟨27, false, (431679/1000000)⟩, ⟨367, false, (47031/200000)⟩, ⟨589, false, (112781780029/200000000000)⟩, ⟨489, false, (32325157521/62500000000)⟩, ⟨149, false, (55204974793/125000000000)⟩, ⟨148, false, (563653/1000000)⟩, ⟨145, false, (11098801653/25000000000)⟩, ⟨139, false, (1834231513/3125000000)⟩, ⟨138, false, (27679485297/50000000000)⟩, ⟨358, false, (24986230973/62500000000)⟩, ⟨135, false, (167001/200000)⟩, ⟨349, false, (29960677691/40000000000)⟩, ⟨289, false, (856553/1000000)⟩, ⟨129, false, (21308877919/50000000000)⟩, ⟨128, false, (72900598119/100000000000)⟩, ⟨258, false, (38365634457/50000000000)⟩, ⟨125, false, (377342748303/500000000000)⟩, ⟨249, false, (856553/1000000)⟩, ⟨124, false, (780393/1000000)⟩, ⟨245, false, (313980635773/500000000000)⟩, ⟨123, false, (269843511147/500000000000)⟩, ⟨58, false, (205230155531/250000000000)⟩, ⟨49, false, (100903981617/125000000000)⟩, ⟨14, false, (648319/1000000)⟩, ⟨45, false, (39563758823/62500000000)⟩, ⟨39, false, (12133529341/15625000000)⟩, ⟨38, false, (83892439369/200000000000)⟩, ⟨13, false, (108269921319/200000000000)⟩, ⟨35, false, (167001/200000)⟩, ⟨34, false, (143717207599/200000000000)⟩, ⟨28, false, (413475366047/1000000000000)⟩, ⟨25, false, (154419727287/250000000000)⟩, ⟨24, false, (581579450537/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35768830697/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13901198347/25000000000)⟩, ⟨345, true, (32999/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (124112209211/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69744821261/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (487448896989/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 33, 34, 35, 36, 37, 40, 43, 45, 47, 51, 55, 59, 60, 65, 66, 69, 70, 71, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 146, 149] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [68, 38, 100, 102, 101, 27], ⟨269, true, (79107/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [69, 39, 101, 103, 66, 56], ⟨156, false, (596899/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,4, false⟩, [19, 14, 99, 104, 83, 25], ⟨46, false, (173921/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [20, 15, 100, 105, 70, 92], ⟨146, false, (488233/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [21, 16, 101, 106, 102, 92, 11], ⟨169, true, (149737/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [22, 17, 102, 107, 66, 29, 87], ⟨689, false, (481347/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [72, 93, 46, 34, 36, 66], ⟨379, false, (302427/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [73, 94, 47, 35, 50, 31], ⟨478, true, (6101/40000)⟩⟩]
def state12 : List Endpoint := [⟨478, true, (6101/40000)⟩, ⟨379, false, (302427/1000000)⟩, ⟨689, false, (481347/1000000)⟩, ⟨169, true, (149737/1000000)⟩, ⟨146, false, (488233/1000000)⟩, ⟨46, false, (173921/500000)⟩, ⟨156, false, (596899/1000000)⟩, ⟨269, true, (79107/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 1,9, false⟩, [74, 95, 48, 36, 70, 61], ⟨179, false, (49773/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [69, 96, 44, 14, 42, 51, 116], ⟨17, true, (14649/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 96, 99, 25, 49, 42, 21], ⟨67, true, (188351/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [63, 93, 98, 3, 54, 77], ⟨247, false, (65453/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [64, 94, 99, 4, 115, 38, 110], ⟨127, true, (126619/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [65, 95, 100, 5, 114, 38], ⟨279, true, (102631/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [66, 96, 101, 6, 108, 59, 55], ⟨137, true, (273263/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [67, 97, 102, 7, 28, 51, 10], ⟨167, true, (181111/1000000)⟩⟩]
def state13 : List Endpoint := [⟨167, true, (181111/1000000)⟩, ⟨137, true, (273263/1000000)⟩, ⟨279, true, (102631/500000)⟩, ⟨127, true, (126619/500000)⟩, ⟨247, false, (65453/125000)⟩, ⟨67, true, (188351/1000000)⟩, ⟨17, true, (14649/100000)⟩, ⟨179, false, (49773/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [14, 0, 100, 102, 111, 110, 25], ⟨347, true, (226077/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [68, 99, 100, 31, 61, 35, 54], ⟨367, true, (35723/250000)⟩⟩, ⟨.polynomial 0, [0, 102], ⟨35, true, (371371/500000)⟩⟩, ⟨.polynomial 1, [116, 21], ⟨249, true, (369693/500000)⟩⟩, ⟨.polynomial 71, [20, 59, 122], ⟨24, true, (357389/1000000)⟩⟩, ⟨.polynomial 72, [131, 60, 30], ⟨34, true, (102973/250000)⟩⟩, ⟨.polynomial 73, [132, 33, 113], ⟨13, true, (165917/500000)⟩⟩, ⟨.polynomial 74, [133, 12, 5], ⟨37, true, (424243/1000000)⟩⟩]
def state14 : List Endpoint := [⟨37, true, (424243/1000000)⟩, ⟨13, true, (165917/500000)⟩, ⟨34, true, (102973/250000)⟩, ⟨24, true, (357389/1000000)⟩, ⟨249, true, (369693/500000)⟩, ⟨35, true, (371371/500000)⟩, ⟨367, true, (35723/250000)⟩, ⟨347, true, (226077/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 4, [134, 130, 42], ⟨38, true, (308743/1000000)⟩⟩, ⟨.polynomial 75, [48, 134, 40], ⟨45, true, (184599/500000)⟩⟩, ⟨.polynomial 76, [135, 15, 110], ⟨56, true, (374351/1000000)⟩⟩, ⟨.polynomial 77, [129, 124, 39], ⟨247, true, (11807/31250)⟩⟩, ⟨.polynomial 78, [94, 0, 115], ⟨279, false, (385729/1000000)⟩⟩, ⟨.polynomial 6, [128, 16, 115], ⟨125, true, (219619/500000)⟩⟩, ⟨.polynomial 79, [127, 126, 33], ⟨278, true, (74977/200000)⟩⟩, ⟨.polynomial 80, [127, 30, 32], ⟨289, true, (94751/200000)⟩⟩]
def state15 : List Endpoint := [⟨289, true, (94751/200000)⟩, ⟨278, true, (74977/200000)⟩, ⟨125, true, (219619/500000)⟩, ⟨279, false, (385729/1000000)⟩, ⟨247, true, (11807/31250)⟩, ⟨56, true, (374351/1000000)⟩, ⟨45, true, (184599/500000)⟩, ⟨38, true, (308743/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨289, true, (94751/200000)⟩, ⟨278, true, (74977/200000)⟩, ⟨125, true, (219619/500000)⟩, ⟨279, false, (385729/1000000)⟩, ⟨247, true, (11807/31250)⟩, ⟨56, true, (374351/1000000)⟩, ⟨45, true, (184599/500000)⟩, ⟨38, true, (308743/1000000)⟩, ⟨37, true, (424243/1000000)⟩, ⟨13, true, (165917/500000)⟩, ⟨34, true, (102973/250000)⟩, ⟨24, true, (357389/1000000)⟩, ⟨249, true, (369693/500000)⟩, ⟨35, true, (371371/500000)⟩, ⟨367, true, (35723/250000)⟩, ⟨347, true, (226077/1000000)⟩, ⟨167, true, (181111/1000000)⟩, ⟨137, true, (273263/1000000)⟩, ⟨279, true, (102631/500000)⟩, ⟨127, true, (126619/500000)⟩, ⟨247, false, (65453/125000)⟩, ⟨17, true, (14649/100000)⟩, ⟨179, false, (49773/200000)⟩, ⟨478, true, (6101/40000)⟩, ⟨379, false, (302427/1000000)⟩, ⟨689, false, (481347/1000000)⟩, ⟨146, false, (488233/1000000)⟩, ⟨46, false, (173921/500000)⟩, ⟨679, true, (8721/62500)⟩, ⟨678, true, (37777/200000)⟩, ⟨137, false, (232851/500000)⟩, ⟨47, false, (381407/1000000)⟩, ⟨179, true, (60163/500000)⟩, ⟨468, true, (139033/1000000)⟩, ⟨356, false, (10007/25000)⟩, ⟨467, true, (11989/62500)⟩, ⟨457, true, (58137/500000)⟩, ⟨357, true, (165249/1000000)⟩, ⟨368, true, (122743/1000000)⟩, ⟨134, false, (718023/1000000)⟩, ⟨369, false, (31393/100000)⟩, ⟨234, true, (15583/100000)⟩, ⟨59, true, (9269/62500)⟩, ⟨47, true, (39981/250000)⟩, ⟨245, true, (441793/1000000)⟩, ⟨235, true, (403541/1000000)⟩, ⟨25, true, (103461/250000)⟩, ⟨379, true, (37167/250000)⟩, ⟨478, false, (331203/1000000)⟩, ⟨456, false, (220981/500000)⟩, ⟨368, false, (233463/1000000)⟩, ⟨27, false, (431679/1000000)⟩, ⟨367, false, (47031/200000)⟩, ⟨589, false, (112781780029/200000000000)⟩, ⟨489, false, (32325157521/62500000000)⟩, ⟨149, false, (55204974793/125000000000)⟩, ⟨148, false, (563653/1000000)⟩, ⟨145, false, (11098801653/25000000000)⟩, ⟨139, false, (1834231513/3125000000)⟩, ⟨138, false, (27679485297/50000000000)⟩, ⟨358, false, (24986230973/62500000000)⟩, ⟨135, false, (167001/200000)⟩, ⟨349, false, (29960677691/40000000000)⟩, ⟨289, false, (856553/1000000)⟩, ⟨129, false, (21308877919/50000000000)⟩, ⟨128, false, (72900598119/100000000000)⟩, ⟨258, false, (38365634457/50000000000)⟩, ⟨249, false, (856553/1000000)⟩, ⟨124, false, (780393/1000000)⟩, ⟨245, false, (313980635773/500000000000)⟩, ⟨123, false, (269843511147/500000000000)⟩, ⟨58, false, (205230155531/250000000000)⟩, ⟨49, false, (100903981617/125000000000)⟩, ⟨14, false, (648319/1000000)⟩, ⟨45, false, (39563758823/62500000000)⟩, ⟨39, false, (12133529341/15625000000)⟩, ⟨38, false, (83892439369/200000000000)⟩, ⟨13, false, (108269921319/200000000000)⟩, ⟨35, false, (167001/200000)⟩, ⟨34, false, (143717207599/200000000000)⟩, ⟨28, false, (413475366047/1000000000000)⟩, ⟨25, false, (154419727287/250000000000)⟩, ⟨24, false, (581579450537/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35768830697/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13901198347/25000000000)⟩, ⟨345, true, (32999/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (124112209211/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69744821261/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (487448896989/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 34, 35, 36, 38, 39, 40, 42, 44, 47, 48, 50, 51, 52, 53, 54, 55, 61, 63, 66, 67, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 81, [15, 47, 88], ⟨349, true, (93549/200000)⟩⟩, ⟨.polynomial 82, [38, 48, 85], ⟨359, true, (406917/1000000)⟩⟩, ⟨.polynomial 83, [38, 91, 89], ⟨145, true, (151137/500000)⟩⟩, ⟨.polynomial 84, [92, 91, 35], ⟨149, true, (153163/500000)⟩⟩, ⟨.polynomial 85, [39, 92, 32], ⟨469, true, (10609/25000)⟩⟩, ⟨.polynomial 8, [28, 93, 88], ⟨489, true, (13541/40000)⟩⟩, ⟨.polynomial 9, [93, 91, 22], ⟨156, true, (367111/1000000)⟩⟩, ⟨.polynomial 86, [20, 112, 16, 49, 82], ⟨15, true, (38081/250000)⟩⟩]
def state16 : List Endpoint := [⟨15, true, (38081/250000)⟩, ⟨156, true, (367111/1000000)⟩, ⟨489, true, (13541/40000)⟩, ⟨469, true, (10609/25000)⟩, ⟨149, true, (153163/500000)⟩, ⟨145, true, (151137/500000)⟩, ⟨359, true, (406917/1000000)⟩, ⟨349, true, (93549/200000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 87, [19, 107, 54, 108, 77], ⟨26, true, (57109/500000)⟩⟩, ⟨.polynomial 11, [20, 106, 118, 21, 77], ⟨29, true, (144951/1000000)⟩⟩, ⟨.polynomial 13, [111, 109, 110, 12, 79], ⟨126, true, (147683/1000000)⟩⟩, ⟨.polynomial 88, [111, 29, 23, 107, 31], ⟨269, true, (167777/1000000)⟩⟩, ⟨.polynomial 16, [22, 103, 120, 106, 89], ⟨346, true, (33257/200000)⟩⟩, ⟨.polynomial 17, [22, 106, 20, 107, 92], ⟨138, true, (140927/500000)⟩⟩, ⟨.polynomial 18, [27, 105, 122, 106, 91], ⟨356, true, (45183/200000)⟩⟩, ⟨.polynomial 20, [56, 9, 27, 108, 77], ⟨248, true, (20279/125000)⟩⟩]
def state17 : List Endpoint := [⟨248, true, (20279/125000)⟩, ⟨356, true, (45183/200000)⟩, ⟨138, true, (140927/500000)⟩, ⟨346, true, (33257/200000)⟩, ⟨269, true, (167777/1000000)⟩, ⟨126, true, (147683/1000000)⟩, ⟨29, true, (144951/1000000)⟩, ⟨26, true, (57109/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 22, [110, 10, 109, 12, 78], ⟨148, true, (57869/200000)⟩⟩, ⟨.polynomial 89, [30, 115, 124, 62, 98], ⟨357, true, (43147/250000)⟩⟩, ⟨.polynomial 23, [24, 116, 125, 62, 99], ⟨457, true, (24421/200000)⟩⟩, ⟨.polynomial 90, [11, 1, 126, 111, 97], ⟨157, true, (11903/125000)⟩⟩, ⟨.polynomial 24, [29, 16, 125, 114, 78], ⟨14, true, (65321/250000)⟩⟩, ⟨.polynomial 24, [30, 17, 126, 115, 94], ⟨139, true, (236553/1000000)⟩⟩, ⟨.polynomial 27, [130, 15, 27, 113, 56], ⟨16, true, (172269/1000000)⟩⟩, ⟨.polynomial 91, [31, 55, 44, 70, 53], ⟨79, true, (78189/500000)⟩⟩]
def state18 : List Endpoint := [⟨79, true, (78189/500000)⟩, ⟨16, true, (172269/1000000)⟩, ⟨139, true, (236553/1000000)⟩, ⟨14, true, (65321/250000)⟩, ⟨157, true, (11903/125000)⟩, ⟨457, true, (24421/200000)⟩, ⟨357, true, (43147/250000)⟩, ⟨148, true, (57869/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 92, [28, 107, 25, 112, 27], ⟨478, true, (181479/1000000)⟩⟩, ⟨.polynomial 93, [15, 21, 130, 37, 97], ⟨129, true, (140189/1000000)⟩⟩, ⟨.polynomial 94, [0, 20, 26, 22, 93], ⟨189, true, (3513/15625)⟩⟩, ⟨.polynomial 30, [39, 110, 27, 115, 81], ⟨279, true, (218139/1000000)⟩⟩, ⟨.polynomial 31, [122, 33, 119, 34, 15, 20, 106], ⟨146, true, (160371/500000)⟩⟩, ⟨.polynomial 95, [130, 133, 12, 20, 13, 6, 94], ⟨46, true, (154849/1000000)⟩⟩, ⟨.polynomial 96, [26, 21, 4, 0, 42, 7, 98], ⟨69, true, (235867/1000000)⟩⟩, ⟨.polynomial 97, [126, 135, 121, 139, 124, 36, 58], ⟨358, true, (33813/200000)⟩⟩]
def state19 : List Endpoint := [⟨358, true, (33813/200000)⟩, ⟨69, true, (235867/1000000)⟩, ⟨46, true, (154849/1000000)⟩, ⟨146, true, (160371/500000)⟩, ⟨279, true, (218139/1000000)⟩, ⟨189, true, (3513/15625)⟩, ⟨129, true, (140189/1000000)⟩, ⟨478, true, (181479/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 32, [126, 136, 15, 140, 125, 9, 91], ⟨46, true, (170961/1000000)⟩⟩, ⟨.polynomial 98, [126, 2, 27, 141, 32, 137, 60], ⟨389, true, (69657/250000)⟩⟩, ⟨.polynomial 99, [127, 10, 28, 42, 0, 77, 96], ⟨78, true, (270647/1000000)⟩⟩, ⟨.polynomial 100, [44, 47, 13, 46, 140, 76, 103], ⟨39, true, (441299/1000000)⟩⟩, ⟨.polynomial 101, [41, 20, 140, 80, 142, 136, 118], ⟨568, true, (253019/1000000)⟩⟩, ⟨.polynomial 102, [120, 138, 10, 41, 69, 21, 104], ⟨178, true, (182543/1000000)⟩⟩, ⟨.polynomial 103, [131, 26, 32, 141, 4, 138, 100], ⟨268, true, (97459/1000000)⟩⟩, ⟨.polynomial 104, [18, 37, 35, 52, 144, 134, 100], ⟨49, true, (83637/200000)⟩⟩]
def state20 : List Endpoint := [⟨49, true, (83637/200000)⟩, ⟨268, true, (97459/1000000)⟩, ⟨178, true, (182543/1000000)⟩, ⟨568, true, (253019/1000000)⟩, ⟨39, true, (441299/1000000)⟩, ⟨78, true, (270647/1000000)⟩, ⟨389, true, (69657/250000)⟩, ⟨46, true, (170961/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨49, true, (83637/200000)⟩, ⟨268, true, (97459/1000000)⟩, ⟨178, true, (182543/1000000)⟩, ⟨568, true, (253019/1000000)⟩, ⟨39, true, (441299/1000000)⟩, ⟨78, true, (270647/1000000)⟩, ⟨389, true, (69657/250000)⟩, ⟨46, true, (170961/1000000)⟩, ⟨358, true, (33813/200000)⟩, ⟨69, true, (235867/1000000)⟩, ⟨146, true, (160371/500000)⟩, ⟨279, true, (218139/1000000)⟩, ⟨189, true, (3513/15625)⟩, ⟨129, true, (140189/1000000)⟩, ⟨478, true, (181479/1000000)⟩, ⟨16, true, (172269/1000000)⟩, ⟨157, true, (11903/125000)⟩, ⟨457, true, (24421/200000)⟩, ⟨357, true, (43147/250000)⟩, ⟨148, true, (57869/200000)⟩, ⟨248, true, (20279/125000)⟩, ⟨356, true, (45183/200000)⟩, ⟨138, true, (140927/500000)⟩, ⟨346, true, (33257/200000)⟩, ⟨269, true, (167777/1000000)⟩, ⟨126, true, (147683/1000000)⟩, ⟨26, true, (57109/500000)⟩, ⟨15, true, (38081/250000)⟩, ⟨156, true, (367111/1000000)⟩, ⟨489, true, (13541/40000)⟩, ⟨469, true, (10609/25000)⟩, ⟨149, true, (153163/500000)⟩, ⟨145, true, (151137/500000)⟩, ⟨278, true, (74977/200000)⟩, ⟨247, true, (11807/31250)⟩, ⟨56, true, (374351/1000000)⟩, ⟨38, true, (308743/1000000)⟩, ⟨37, true, (424243/1000000)⟩, ⟨13, true, (165917/500000)⟩, ⟨34, true, (102973/250000)⟩, ⟨249, true, (369693/500000)⟩, ⟨35, true, (371371/500000)⟩, ⟨367, true, (35723/250000)⟩, ⟨347, true, (226077/1000000)⟩, ⟨167, true, (181111/1000000)⟩, ⟨137, true, (273263/1000000)⟩, ⟨127, true, (126619/500000)⟩, ⟨247, false, (65453/125000)⟩, ⟨17, true, (14649/100000)⟩, ⟨179, false, (49773/200000)⟩, ⟨379, false, (302427/1000000)⟩, ⟨689, false, (481347/1000000)⟩, ⟨146, false, (488233/1000000)⟩, ⟨678, true, (37777/200000)⟩, ⟨137, false, (232851/500000)⟩, ⟨47, false, (381407/1000000)⟩, ⟨179, true, (60163/500000)⟩, ⟨468, true, (139033/1000000)⟩, ⟨368, true, (122743/1000000)⟩, ⟨134, false, (718023/1000000)⟩, ⟨369, false, (31393/100000)⟩, ⟨245, true, (441793/1000000)⟩, ⟨25, true, (103461/250000)⟩, ⟨379, true, (37167/250000)⟩, ⟨478, false, (331203/1000000)⟩, ⟨456, false, (220981/500000)⟩, ⟨368, false, (233463/1000000)⟩, ⟨27, false, (431679/1000000)⟩, ⟨367, false, (47031/200000)⟩, ⟨589, false, (112781780029/200000000000)⟩, ⟨489, false, (32325157521/62500000000)⟩, ⟨149, false, (55204974793/125000000000)⟩, ⟨148, false, (563653/1000000)⟩, ⟨145, false, (11098801653/25000000000)⟩, ⟨358, false, (24986230973/62500000000)⟩, ⟨135, false, (167001/200000)⟩, ⟨349, false, (29960677691/40000000000)⟩, ⟨289, false, (856553/1000000)⟩, ⟨129, false, (21308877919/50000000000)⟩, ⟨128, false, (72900598119/100000000000)⟩, ⟨258, false, (38365634457/50000000000)⟩, ⟨249, false, (856553/1000000)⟩, ⟨124, false, (780393/1000000)⟩, ⟨245, false, (313980635773/500000000000)⟩, ⟨123, false, (269843511147/500000000000)⟩, ⟨58, false, (205230155531/250000000000)⟩, ⟨45, false, (39563758823/62500000000)⟩, ⟨39, false, (12133529341/15625000000)⟩, ⟨38, false, (83892439369/200000000000)⟩, ⟨13, false, (108269921319/200000000000)⟩, ⟨35, false, (167001/200000)⟩, ⟨34, false, (143717207599/200000000000)⟩, ⟨28, false, (413475366047/1000000000000)⟩, ⟨25, false, (154419727287/250000000000)⟩, ⟨24, false, (581579450537/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35768830697/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13901198347/25000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69744821261/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 41, 44, 45, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 64, 65, 66, 69, 70, 71, 72, 73, 78, 79, 80, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 133, 134, 136, 138, 139, 140, 141, 142, 143, 144, 145, 147, 148, 149] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 36, [61, 102, 108, 105, 109, 103, 84], ⟨456, true, (27057/100000)⟩⟩, ⟨.polynomial 37, [110, 46, 107, 106, 35, 103, 85], ⟨467, true, (13001/62500)⟩⟩, ⟨.polynomial 105, [33, 118, 116, 25, 2, 104, 62], ⟨14, true, (263893/1000000)⟩⟩, ⟨.polynomial 106, [51, 61, 5, 119, 8, 105, 71], ⟨18, true, (63923/250000)⟩⟩, ⟨.polynomial 40, [35, 116, 17, 27, 44, 106, 86], ⟨369, true, (154489/1000000)⟩⟩, ⟨.polynomial 107, [25, 0, 34, 117, 45, 63, 82], ⟨346, true, (2687/15625)⟩⟩, ⟨.polynomial 108, [33, 69, 104, 43, 120, 24, 60], ⟨59, true, (167813/1000000)⟩⟩, ⟨.polynomial 41, [69, 107, 114, 4, 122, 117, 80], ⟨27, true, (32357/125000)⟩⟩]
def state21 : List Endpoint := [⟨27, true, (32357/125000)⟩, ⟨59, true, (167813/1000000)⟩, ⟨346, true, (2687/15625)⟩, ⟨369, true, (154489/1000000)⟩, ⟨18, true, (63923/250000)⟩, ⟨14, true, (263893/1000000)⟩, ⟨467, true, (13001/62500)⟩, ⟨456, true, (27057/100000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 109, [49, 27, 16, 5, 44, 40, 67], ⟨58, true, (491417/1000000)⟩⟩, ⟨.polynomial 110, [45, 40, 15, 6, 13, 28, 68], ⟨89, true, (25747/62500)⟩⟩, ⟨.polynomial 42, [45, 110, 107, 7, 125, 20, 83], ⟨67, true, (20089/100000)⟩⟩, ⟨.polynomial 111, [128, 41, 24, 18, 125, 120, 63], ⟨29, true, (147637/1000000)⟩⟩, ⟨.polynomial 112, [129, 111, 126, 46, 0, 112, 67], ⟨129, true, (150801/1000000)⟩⟩, ⟨.polynomial 43, [54, 113, 40, 56, 51, 30, 88], ⟨47, true, (17249/100000)⟩⟩, ⟨.polynomial 113, [55, 28, 22, 0, 50, 31, 99], ⟨347, true, (122821/500000)⟩⟩, ⟨.polynomial 114, [53, 114, 129, 0, 19, 115, 70], ⟨139, true, (248411/1000000)⟩⟩]
def state22 : List Endpoint := [⟨139, true, (248411/1000000)⟩, ⟨347, true, (122821/500000)⟩, ⟨47, true, (17249/100000)⟩, ⟨129, true, (150801/1000000)⟩, ⟨29, true, (147637/1000000)⟩, ⟨67, true, (20089/100000)⟩, ⟨89, true, (25747/62500)⟩, ⟨58, true, (491417/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 44, [24, 31, 7, 118, 52, 44, 106], ⟨168, true, (225351/1000000)⟩⟩, ⟨.polynomial 115, [48, 18, 4, 74, 57, 0, 99], ⟨689, true, (278631/1000000)⟩⟩, ⟨.polynomial 116, [122, 42, 38, 13, 129, 48, 69], ⟨234, true, (83237/500000)⟩⟩, ⟨.polynomial 45, [129, 114, 50, 52, 6, 33, 100], ⟨178, true, (226599/1000000)⟩⟩, ⟨.polynomial 117, [59, 76, 17, 83, 58, 119, 79], ⟨79, true, (41661/250000)⟩⟩, ⟨.polynomial 118, [60, 116, 125, 0, 57, 120, 71], ⟨48, true, (272849/1000000)⟩⟩, ⟨.polynomial 46, [127, 117, 44, 121, 126, 78, 72], ⟨148, true, (147333/500000)⟩⟩, ⟨.polynomial 46, [128, 118, 45, 122, 127, 79, 95], ⟨379, true, (79051/500000)⟩⟩]
def state23 : List Endpoint := [⟨379, true, (79051/500000)⟩, ⟨148, true, (147333/500000)⟩, ⟨48, true, (272849/1000000)⟩, ⟨79, true, (41661/250000)⟩, ⟨178, true, (226599/1000000)⟩, ⟨234, true, (83237/500000)⟩, ⟨689, true, (278631/1000000)⟩, ⟨168, true, (225351/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨379, true, (79051/500000)⟩, ⟨148, true, (147333/500000)⟩, ⟨48, true, (272849/1000000)⟩, ⟨178, true, (226599/1000000)⟩, ⟨234, true, (83237/500000)⟩, ⟨689, true, (278631/1000000)⟩, ⟨168, true, (225351/1000000)⟩, ⟨139, true, (248411/1000000)⟩, ⟨347, true, (122821/500000)⟩, ⟨47, true, (17249/100000)⟩, ⟨129, true, (150801/1000000)⟩, ⟨67, true, (20089/100000)⟩, ⟨89, true, (25747/62500)⟩, ⟨27, true, (32357/125000)⟩, ⟨59, true, (167813/1000000)⟩, ⟨346, true, (2687/15625)⟩, ⟨369, true, (154489/1000000)⟩, ⟨18, true, (63923/250000)⟩, ⟨14, true, (263893/1000000)⟩, ⟨467, true, (13001/62500)⟩, ⟨456, true, (27057/100000)⟩, ⟨268, true, (97459/1000000)⟩, ⟨568, true, (253019/1000000)⟩, ⟨389, true, (69657/250000)⟩, ⟨46, true, (170961/1000000)⟩, ⟨358, true, (33813/200000)⟩, ⟨69, true, (235867/1000000)⟩, ⟨146, true, (160371/500000)⟩, ⟨279, true, (218139/1000000)⟩, ⟨189, true, (3513/15625)⟩, ⟨478, true, (181479/1000000)⟩, ⟨16, true, (172269/1000000)⟩, ⟨157, true, (11903/125000)⟩, ⟨457, true, (24421/200000)⟩, ⟨357, true, (43147/250000)⟩, ⟨248, true, (20279/125000)⟩, ⟨356, true, (45183/200000)⟩, ⟨138, true, (140927/500000)⟩, ⟨269, true, (167777/1000000)⟩, ⟨126, true, (147683/1000000)⟩, ⟨26, true, (57109/500000)⟩, ⟨15, true, (38081/250000)⟩, ⟨149, true, (153163/500000)⟩, ⟨56, true, (374351/1000000)⟩, ⟨38, true, (308743/1000000)⟩, ⟨249, true, (369693/500000)⟩, ⟨35, true, (371371/500000)⟩, ⟨367, true, (35723/250000)⟩, ⟨167, true, (181111/1000000)⟩, ⟨127, true, (126619/500000)⟩, ⟨247, false, (65453/125000)⟩, ⟨179, false, (49773/200000)⟩, ⟨689, false, (481347/1000000)⟩, ⟨678, true, (37777/200000)⟩, ⟨137, false, (232851/500000)⟩, ⟨478, false, (331203/1000000)⟩, ⟨456, false, (220981/500000)⟩, ⟨368, false, (233463/1000000)⟩, ⟨27, false, (431679/1000000)⟩, ⟨589, false, (112781780029/200000000000)⟩, ⟨489, false, (32325157521/62500000000)⟩, ⟨149, false, (55204974793/125000000000)⟩, ⟨145, false, (11098801653/25000000000)⟩, ⟨358, false, (24986230973/62500000000)⟩, ⟨349, false, (29960677691/40000000000)⟩, ⟨289, false, (856553/1000000)⟩, ⟨129, false, (21308877919/50000000000)⟩, ⟨128, false, (72900598119/100000000000)⟩, ⟨258, false, (38365634457/50000000000)⟩, ⟨249, false, (856553/1000000)⟩, ⟨124, false, (780393/1000000)⟩, ⟨245, false, (313980635773/500000000000)⟩, ⟨123, false, (269843511147/500000000000)⟩, ⟨58, false, (205230155531/250000000000)⟩, ⟨45, false, (39563758823/62500000000)⟩, ⟨39, false, (12133529341/15625000000)⟩, ⟨38, false, (83892439369/200000000000)⟩, ⟨13, false, (108269921319/200000000000)⟩, ⟨35, false, (167001/200000)⟩, ⟨34, false, (143717207599/200000000000)⟩, ⟨28, false, (413475366047/1000000000000)⟩, ⟨25, false, (154419727287/250000000000)⟩, ⟨24, false, (581579450537/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35768830697/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13901198347/25000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 44, 45, 46, 48, 49, 50, 51, 55, 59, 60, 64, 65, 66, 68, 70, 71, 73, 75, 77, 78, 88, 89, 90, 91, 93, 94, 95, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 47, [40, 24, 97], ⟨24, true, (378179/1000000)⟩⟩, ⟨.polynomial 48, [14, 103, 96], ⟨25, true, (55607/125000)⟩⟩, ⟨.polynomial 49, [105, 26, 17], ⟨34, true, (435929/1000000)⟩⟩, ⟨.polynomial 50, [81, 106, 39], ⟨56, false, (51609/100000)⟩⟩, ⟨.polynomial 50, [82, 107, 47], ⟨356, false, (183827/500000)⟩⟩, ⟨.polynomial 51, [108, 36, 95], ⟨13, true, (358269/1000000)⟩⟩, ⟨.polynomial 119, [109, 17, 53], ⟨37, true, (218391/500000)⟩⟩, ⟨.polynomial 52, [110, 33, 23], ⟨39, true, (120839/250000)⟩⟩]
def state24 : List Endpoint := [⟨39, true, (120839/250000)⟩, ⟨37, true, (218391/500000)⟩, ⟨13, true, (358269/1000000)⟩, ⟨356, false, (183827/500000)⟩, ⟨56, false, (51609/100000)⟩, ⟨34, true, (435929/1000000)⟩, ⟨25, true, (55607/125000)⟩, ⟨24, true, (378179/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 53, [17, 110, 41], ⟨45, true, (77519/200000)⟩⟩, ⟨.polynomial 54, [111, 20, 94], ⟨56, true, (38689/100000)⟩⟩, ⟨.polynomial 55, [109, 106, 46], ⟨235, true, (82383/200000)⟩⟩, ⟨.polynomial 57, [108, 107, 31], ⟨245, true, (45657/100000)⟩⟩, ⟨.polynomial 120, [109, 51, 39], ⟨124, true, (22457/40000)⟩⟩, ⟨.polynomial 58, [110, 107, 32], ⟨247, true, (12313/31250)⟩⟩, ⟨.polynomial 121, [0, 83, 101], ⟨279, false, (369537/1000000)⟩⟩, ⟨.polynomial 122, [110, 64, 47], ⟨125, true, (220731/500000)⟩⟩]
def state25 : List Endpoint := [⟨125, true, (220731/500000)⟩, ⟨279, false, (369537/1000000)⟩, ⟨247, true, (12313/31250)⟩, ⟨124, true, (22457/40000)⟩, ⟨245, true, (45657/100000)⟩, ⟨235, true, (82383/200000)⟩, ⟨56, true, (38689/100000)⟩, ⟨45, true, (77519/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 59, [112, 37, 38], ⟨258, true, (221739/500000)⟩⟩, ⟨.polynomial 61, [56, 38, 23], ⟨128, true, (470493/1000000)⟩⟩, ⟨.polynomial 62, [112, 39, 71], ⟨278, true, (23709/62500)⟩⟩, ⟨.polynomial 63, [40, 57, 24], ⟨289, true, (543867/1000000)⟩⟩, ⟨.polynomial 123, [28, 20, 107], ⟨349, true, (62093/125000)⟩⟩, ⟨.polynomial 124, [55, 21, 105], ⟨359, true, (42369/100000)⟩⟩, ⟨.polynomial 125, [76, 22, 73], ⟨139, false, (111293/200000)⟩⟩, ⟨.polynomial 126, [80, 39, 75], ⟨389, false, (560321/1000000)⟩⟩]
def state26 : List Endpoint := [⟨389, false, (560321/1000000)⟩, ⟨139, false, (111293/200000)⟩, ⟨359, true, (42369/100000)⟩, ⟨349, true, (62093/125000)⟩, ⟨289, true, (543867/1000000)⟩, ⟨278, true, (23709/62500)⟩, ⟨128, true, (470493/1000000)⟩, ⟨258, true, (221739/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 64, [57, 112, 56], ⟨145, true, (310329/1000000)⟩⟩, ⟨.polynomial 65, [55, 112, 108], ⟨489, true, (367479/1000000)⟩⟩, ⟨.polynomial 127, [58, 111, 74], ⟨156, true, (73867/200000)⟩⟩, ⟨.polynomial 128, [107, 38, 80], ⟨58, true, (515699/1000000)⟩⟩, ⟨.polynomial 129, [48, 23], ⟨345, true, (17333/100000)⟩⟩, ⟨.polynomial 70, [4], ⟨134, false, (689671/1000000)⟩⟩, ⟨.polynomial 130, [1], ⟨135, false, (82667/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [113, 128, 55, 71, 75, 129, 123], ⟨368, true, (127499/1000000)⟩⟩]
def state27 : List Endpoint := [⟨368, true, (127499/1000000)⟩, ⟨135, false, (82667/100000)⟩, ⟨134, false, (689671/1000000)⟩, ⟨345, true, (17333/100000)⟩, ⟨58, true, (515699/1000000)⟩, ⟨156, true, (73867/200000)⟩, ⟨489, true, (367479/1000000)⟩, ⟨145, true, (310329/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [113, 127, 134, 45, 78, 21], ⟨357, true, (173849/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [114, 128, 135, 46, 24, 21], ⟨457, true, (1271/10000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [115, 129, 136, 47, 6, 17], ⟨578, true, (144417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [115, 56, 135, 75, 53, 22, 36], ⟨146, true, (67863/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [116, 57, 136, 76, 45, 22, 66], ⟨467, true, (224799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [115, 73, 27, 140, 31, 78], ⟨16, true, (36593/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [116, 74, 28, 141, 30, 52], ⟨69, true, (242647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [117, 75, 29, 142, 117], ⟨356, false, (71023/200000)⟩⟩]
def state28 : List Endpoint := [⟨356, false, (71023/200000)⟩, ⟨69, true, (242647/1000000)⟩, ⟨16, true, (36593/200000)⟩, ⟨467, true, (224799/1000000)⟩, ⟨146, true, (67863/200000)⟩, ⟨578, true, (144417/1000000)⟩, ⟨457, true, (1271/10000)⟩, ⟨357, true, (173849/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [118, 76, 30, 143, 116, 103], ⟨368, false, (111459/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [119, 77, 31, 144, 116, 19], ⟨369, false, (56613/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,8, true⟩, [120, 9, 144, 35, 122, 140, 110], ⟨278, false, (23913/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [121, 10, 145, 36, 84, 134], ⟨157, true, (47727/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [119, 60, 5, 147, 46, 136, 18], ⟨468, true, (161651/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [119, 11, 147, 54, 146, 87, 131], ⟨179, true, (6217/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [42, 131, 57, 148, 120, 70], ⟨47, false, (374071/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [43, 132, 58, 149, 120, 147], ⟨78, false, (508301/1000000)⟩⟩]
def state29 : List Endpoint := [⟨78, false, (508301/1000000)⟩, ⟨47, false, (374071/1000000)⟩, ⟨179, true, (6217/50000)⟩, ⟨468, true, (161651/1000000)⟩, ⟨157, true, (47727/500000)⟩, ⟨278, false, (23913/40000)⟩, ⟨369, false, (56613/200000)⟩, ⟨368, false, (111459/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨78, false, (508301/1000000)⟩, ⟨47, false, (374071/1000000)⟩, ⟨179, true, (6217/50000)⟩, ⟨468, true, (161651/1000000)⟩, ⟨157, true, (47727/500000)⟩, ⟨278, false, (23913/40000)⟩, ⟨369, false, (56613/200000)⟩, ⟨368, false, (111459/500000)⟩, ⟨356, false, (71023/200000)⟩, ⟨16, true, (36593/200000)⟩, ⟨467, true, (224799/1000000)⟩, ⟨146, true, (67863/200000)⟩, ⟨578, true, (144417/1000000)⟩, ⟨457, true, (1271/10000)⟩, ⟨368, true, (127499/1000000)⟩, ⟨135, false, (82667/100000)⟩, ⟨134, false, (689671/1000000)⟩, ⟨345, true, (17333/100000)⟩, ⟨58, true, (515699/1000000)⟩, ⟨156, true, (73867/200000)⟩, ⟨489, true, (367479/1000000)⟩, ⟨389, false, (560321/1000000)⟩, ⟨139, false, (111293/200000)⟩, ⟨349, true, (62093/125000)⟩, ⟨289, true, (543867/1000000)⟩, ⟨278, true, (23709/62500)⟩, ⟨128, true, (470493/1000000)⟩, ⟨125, true, (220731/500000)⟩, ⟨279, false, (369537/1000000)⟩, ⟨247, true, (12313/31250)⟩, ⟨124, true, (22457/40000)⟩, ⟨245, true, (45657/100000)⟩, ⟨56, true, (38689/100000)⟩, ⟨13, true, (358269/1000000)⟩, ⟨56, false, (51609/100000)⟩, ⟨34, true, (435929/1000000)⟩, ⟨25, true, (55607/125000)⟩, ⟨24, true, (378179/1000000)⟩, ⟨379, true, (79051/500000)⟩, ⟨48, true, (272849/1000000)⟩, ⟨178, true, (226599/1000000)⟩, ⟨234, true, (83237/500000)⟩, ⟨168, true, (225351/1000000)⟩, ⟨139, true, (248411/1000000)⟩, ⟨47, true, (17249/100000)⟩, ⟨129, true, (150801/1000000)⟩, ⟨67, true, (20089/100000)⟩, ⟨89, true, (25747/62500)⟩, ⟨59, true, (167813/1000000)⟩, ⟨369, true, (154489/1000000)⟩, ⟨18, true, (63923/250000)⟩, ⟨14, true, (263893/1000000)⟩, ⟨456, true, (27057/100000)⟩, ⟨268, true, (97459/1000000)⟩, ⟨389, true, (69657/250000)⟩, ⟨46, true, (170961/1000000)⟩, ⟨358, true, (33813/200000)⟩, ⟨279, true, (218139/1000000)⟩, ⟨189, true, (3513/15625)⟩, ⟨248, true, (20279/125000)⟩, ⟨356, true, (45183/200000)⟩, ⟨138, true, (140927/500000)⟩, ⟨126, true, (147683/1000000)⟩, ⟨149, true, (153163/500000)⟩, ⟨38, true, (308743/1000000)⟩, ⟨249, true, (369693/500000)⟩, ⟨35, true, (371371/500000)⟩, ⟨247, false, (65453/125000)⟩, ⟨478, false, (331203/1000000)⟩, ⟨456, false, (220981/500000)⟩, ⟨27, false, (431679/1000000)⟩, ⟨589, false, (112781780029/200000000000)⟩, ⟨489, false, (32325157521/62500000000)⟩, ⟨149, false, (55204974793/125000000000)⟩, ⟨145, false, (11098801653/25000000000)⟩, ⟨349, false, (29960677691/40000000000)⟩, ⟨289, false, (856553/1000000)⟩, ⟨129, false, (21308877919/50000000000)⟩, ⟨128, false, (72900598119/100000000000)⟩, ⟨249, false, (856553/1000000)⟩, ⟨124, false, (780393/1000000)⟩, ⟨245, false, (313980635773/500000000000)⟩, ⟨123, false, (269843511147/500000000000)⟩, ⟨58, false, (205230155531/250000000000)⟩, ⟨45, false, (39563758823/62500000000)⟩, ⟨39, false, (12133529341/15625000000)⟩, ⟨13, false, (108269921319/200000000000)⟩, ⟨35, false, (167001/200000)⟩, ⟨34, false, (143717207599/200000000000)⟩, ⟨28, false, (413475366047/1000000000000)⟩, ⟨25, false, (154419727287/250000000000)⟩, ⟨24, false, (581579450537/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13901198347/25000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 32, 33, 34, 35, 36, 38, 42, 44, 45, 46, 47, 48, 50, 51, 52, 54, 55, 57, 58, 59, 60, 62, 64, 65, 66, 68, 69, 71, 72, 73, 76, 77, 83, 84, 85, 87, 90, 92, 93, 94, 98, 103, 104, 106, 107, 108, 109, 110, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [34, 94, 46, 110, 66, 60], ⟨357, true, (174553/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [35, 95, 47, 111, 34, 16, 100], ⟨137, false, (223709/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [36, 96, 48, 112, 66, 58, 16], ⟨378, true, (176339/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [85, 102, 65, 110, 28, 0, 43], ⟨678, true, (109991/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [86, 103, 66, 111, 61, 42, 6], ⟨679, true, (74871/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [87, 104, 67, 112, 29, 59, 63], ⟨689, true, (294529/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [87, 58, 110, 111, 43, 42], ⟨26, true, (12189/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [88, 59, 111, 112, 37, 34], ⟨126, true, (5941/40000)⟩⟩]
def state30 : List Endpoint := [⟨126, true, (5941/40000)⟩, ⟨26, true, (12189/100000)⟩, ⟨689, true, (294529/1000000)⟩, ⟨679, true, (74871/500000)⟩, ⟨678, true, (109991/500000)⟩, ⟨378, true, (176339/1000000)⟩, ⟨137, false, (223709/500000)⟩, ⟨357, true, (174553/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,4, false⟩, [75, 18, 110, 113, 99, 52], ⟨46, false, (172179/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [76, 19, 111, 114, 74, 66], ⟨269, true, (10629/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [77, 20, 112, 115, 90, 107], ⟨146, false, (486667/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [78, 21, 113, 116, 56, 74, 13], ⟨169, true, (84011/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 7,9, true⟩, [79, 22, 114, 117, 40, 108], ⟨679, false, (110877/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [80, 23, 115, 118, 89, 33, 105], ⟨689, false, (470507/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,4, false⟩, [93, 110, 71, 43, 55, 37], ⟨347, true, (123289/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [94, 111, 72, 44, 74, 35], ⟨478, true, (37331/200000)⟩⟩]
def state31 : List Endpoint := [⟨478, true, (37331/200000)⟩, ⟨347, true, (123289/500000)⟩, ⟨689, false, (470507/1000000)⟩, ⟨679, false, (110877/500000)⟩, ⟨169, true, (84011/500000)⟩, ⟨146, false, (486667/1000000)⟩, ⟨269, true, (10629/62500)⟩, ⟨46, false, (172179/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 1,9, false⟩, [95, 112, 73, 45, 93, 89], ⟨179, false, (118403/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [92, 113, 55, 2, 50, 68, 126], ⟨17, true, (20251/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [92, 22, 115, 31, 53, 84, 51], ⟨37, true, (227753/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [93, 23, 116, 32, 74, 51, 28], ⟨67, true, (21963/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [94, 24, 117, 33, 59, 38, 70], ⟨78, true, (313847/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [93, 113, 117, 5, 80, 100], ⟨247, false, (259671/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [94, 114, 118, 6, 52, 48, 67], ⟨127, true, (282121/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [95, 115, 119, 7, 88, 47], ⟨279, true, (115373/500000)⟩⟩]
def state32 : List Endpoint := [⟨279, true, (115373/500000)⟩, ⟨127, true, (282121/1000000)⟩, ⟨247, false, (259671/500000)⟩, ⟨78, true, (313847/1000000)⟩, ⟨67, true, (21963/100000)⟩, ⟨37, true, (227753/500000)⟩, ⟨17, true, (20251/125000)⟩, ⟨179, false, (118403/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [96, 116, 120, 8, 125, 85, 67], ⟨137, true, (309741/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [96, 117, 118, 37, 85, 39, 74], ⟨367, true, (150641/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [97, 118, 119, 38, 45, 68, 14], ⟨167, true, (210677/1000000)⟩⟩, ⟨.polynomial 0, [1, 121], ⟨35, true, (750491/1000000)⟩⟩, ⟨.polynomial 1, [130, 23], ⟨249, true, (93699/125000)⟩⟩, ⟨.polynomial 71, [22, 84, 134], ⟨24, true, (385851/1000000)⟩⟩, ⟨.polynomial 131, [117, 140, 29], ⟨37, false, (141863/250000)⟩⟩, ⟨.polynomial 131, [118, 12, 141], ⟨357, false, (286499/1000000)⟩⟩]
def state33 : List Endpoint := [⟨357, false, (286499/1000000)⟩, ⟨37, false, (141863/250000)⟩, ⟨24, true, (385851/1000000)⟩, ⟨249, true, (93699/125000)⟩, ⟨35, true, (750491/1000000)⟩, ⟨167, true, (210677/1000000)⟩, ⟨367, true, (150641/1000000)⟩, ⟨137, true, (309741/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨357, false, (286499/1000000)⟩, ⟨37, false, (141863/250000)⟩, ⟨24, true, (385851/1000000)⟩, ⟨249, true, (93699/125000)⟩, ⟨35, true, (750491/1000000)⟩, ⟨167, true, (210677/1000000)⟩, ⟨367, true, (150641/1000000)⟩, ⟨137, true, (309741/1000000)⟩, ⟨279, true, (115373/500000)⟩, ⟨127, true, (282121/1000000)⟩, ⟨247, false, (259671/500000)⟩, ⟨78, true, (313847/1000000)⟩, ⟨67, true, (21963/100000)⟩, ⟨17, true, (20251/125000)⟩, ⟨179, false, (118403/500000)⟩, ⟨478, true, (37331/200000)⟩, ⟨347, true, (123289/500000)⟩, ⟨689, false, (470507/1000000)⟩, ⟨679, false, (110877/500000)⟩, ⟨146, false, (486667/1000000)⟩, ⟨269, true, (10629/62500)⟩, ⟨46, false, (172179/500000)⟩, ⟨126, true, (5941/40000)⟩, ⟨689, true, (294529/1000000)⟩, ⟨679, true, (74871/500000)⟩, ⟨678, true, (109991/500000)⟩, ⟨137, false, (223709/500000)⟩, ⟨357, true, (174553/1000000)⟩, ⟨78, false, (508301/1000000)⟩, ⟨47, false, (374071/1000000)⟩, ⟨179, true, (6217/50000)⟩, ⟨468, true, (161651/1000000)⟩, ⟨157, true, (47727/500000)⟩, ⟨278, false, (23913/40000)⟩, ⟨369, false, (56613/200000)⟩, ⟨368, false, (111459/500000)⟩, ⟨356, false, (71023/200000)⟩, ⟨16, true, (36593/200000)⟩, ⟨467, true, (224799/1000000)⟩, ⟨146, true, (67863/200000)⟩, ⟨578, true, (144417/1000000)⟩, ⟨457, true, (1271/10000)⟩, ⟨368, true, (127499/1000000)⟩, ⟨135, false, (82667/100000)⟩, ⟨134, false, (689671/1000000)⟩, ⟨345, true, (17333/100000)⟩, ⟨389, false, (560321/1000000)⟩, ⟨139, false, (111293/200000)⟩, ⟨245, true, (45657/100000)⟩, ⟨56, false, (51609/100000)⟩, ⟨25, true, (55607/125000)⟩, ⟨379, true, (79051/500000)⟩, ⟨48, true, (272849/1000000)⟩, ⟨178, true, (226599/1000000)⟩, ⟨234, true, (83237/500000)⟩, ⟨47, true, (17249/100000)⟩, ⟨129, true, (150801/1000000)⟩, ⟨89, true, (25747/62500)⟩, ⟨59, true, (167813/1000000)⟩, ⟨369, true, (154489/1000000)⟩, ⟨14, true, (263893/1000000)⟩, ⟨268, true, (97459/1000000)⟩, ⟨478, false, (331203/1000000)⟩, ⟨456, false, (220981/500000)⟩, ⟨27, false, (431679/1000000)⟩, ⟨589, false, (112781780029/200000000000)⟩, ⟨489, false, (32325157521/62500000000)⟩, ⟨145, false, (11098801653/25000000000)⟩, ⟨349, false, (29960677691/40000000000)⟩, ⟨289, false, (856553/1000000)⟩, ⟨128, false, (72900598119/100000000000)⟩, ⟨249, false, (856553/1000000)⟩, ⟨124, false, (780393/1000000)⟩, ⟨245, false, (313980635773/500000000000)⟩, ⟨123, false, (269843511147/500000000000)⟩, ⟨58, false, (205230155531/250000000000)⟩, ⟨45, false, (39563758823/62500000000)⟩, ⟨39, false, (12133529341/15625000000)⟩, ⟨13, false, (108269921319/200000000000)⟩, ⟨35, false, (167001/200000)⟩, ⟨34, false, (143717207599/200000000000)⟩, ⟨28, false, (413475366047/1000000000000)⟩, ⟨25, false, (154419727287/250000000000)⟩, ⟨24, false, (581579450537/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13901198347/25000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 53, 54, 63, 66, 68, 70, 71, 72, 73, 76, 77, 79, 80, 81, 83, 85, 100, 101, 102, 103, 104, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 73, [103, 37, 91], ⟨13, true, (73793/200000)⟩⟩, ⟨.polynomial 74, [104, 13, 7], ⟨37, true, (463271/1000000)⟩⟩, ⟨.polynomial 74, [3, 105, 8], ⟨67, false, (323811/1000000)⟩⟩, ⟨.polynomial 4, [106, 103, 45], ⟨38, true, (313499/1000000)⟩⟩, ⟨.polynomial 75, [59, 106, 45], ⟨45, true, (39259/100000)⟩⟩, ⟨.polynomial 76, [107, 17, 91], ⟨56, true, (40563/100000)⟩⟩, ⟨.polynomial 132, [108, 17, 46], ⟨58, true, (17227/31250)⟩⟩, ⟨.polynomial 133, [106, 101, 13], ⟨237, true, (336641/1000000)⟩⟩]
def state34 : List Endpoint := [⟨237, true, (336641/1000000)⟩, ⟨58, true, (17227/31250)⟩, ⟨56, true, (40563/100000)⟩, ⟨45, true, (39259/100000)⟩, ⟨38, true, (313499/1000000)⟩, ⟨67, false, (323811/1000000)⟩, ⟨37, true, (463271/1000000)⟩, ⟨13, true, (73793/200000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 134, [105, 30, 47], ⟨124, true, (14521/25000)⟩⟩, ⟨.polynomial 77, [106, 103, 47], ⟨247, true, (410799/1000000)⟩⟩, ⟨.polynomial 78, [81, 0, 98], ⟨279, false, (176377/500000)⟩⟩, ⟨.polynomial 6, [106, 20, 43], ⟨125, true, (18823/40000)⟩⟩, ⟨.polynomial 79, [106, 73, 37], ⟨278, true, (410441/1000000)⟩⟩, ⟨.polynomial 80, [74, 33, 36], ⟨289, true, (140513/250000)⟩⟩, ⟨.polynomial 81, [30, 65, 102], ⟨349, true, (6221/12500)⟩⟩, ⟨.polynomial 135, [42, 22, 47], ⟨135, true, (144937/250000)⟩⟩]
def state35 : List Endpoint := [⟨135, true, (144937/250000)⟩, ⟨349, true, (6221/12500)⟩, ⟨289, true, (140513/250000)⟩, ⟨278, true, (410441/1000000)⟩, ⟨125, true, (18823/40000)⟩, ⟨279, false, (176377/500000)⟩, ⟨247, true, (410799/1000000)⟩, ⟨124, true, (14521/25000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 82, [43, 67, 101], ⟨359, true, (85131/200000)⟩⟩, ⟨.polynomial 83, [58, 106, 49], ⟨145, true, (157777/500000)⟩⟩, ⟨.polynomial 84, [107, 106, 48], ⟨149, true, (15517/50000)⟩⟩, ⟨.polynomial 85, [57, 107, 43], ⟨469, true, (467541/1000000)⟩⟩, ⟨.polynomial 8, [35, 108, 104], ⟨489, true, (74531/200000)⟩⟩, ⟨.polynomial 9, [53, 107, 26], ⟨156, true, (399131/1000000)⟩⟩, ⟨.polynomial 136, [108, 107, 46], ⟨569, true, (167871/500000)⟩⟩, ⟨.polynomial 86, [27, 124, 22, 81, 100], ⟨15, true, (169613/1000000)⟩⟩]
def state36 : List Endpoint := [⟨15, true, (169613/1000000)⟩, ⟨569, true, (167871/500000)⟩, ⟨156, true, (399131/1000000)⟩, ⟨489, true, (74531/200000)⟩, ⟨469, true, (467541/1000000)⟩, ⟨149, true, (15517/50000)⟩, ⟨145, true, (157777/500000)⟩, ⟨359, true, (85131/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 137, [19, 124, 76, 18, 99], ⟨46, true, (89647/500000)⟩⟩, ⟨.polynomial 13, [16, 121, 122, 13, 98], ⟨126, true, (2433/15625)⟩⟩, ⟨.polynomial 88, [123, 34, 29, 120, 36], ⟨269, true, (175551/1000000)⟩⟩, ⟨.polynomial 15, [31, 119, 23, 72, 107], ⟨358, true, (43187/250000)⟩⟩, ⟨.polynomial 18, [32, 119, 131, 12, 106], ⟨356, true, (9141/40000)⟩⟩, ⟨.polynomial 138, [28, 1, 25, 13, 108], ⟨138, true, (73499/250000)⟩⟩, ⟨.polynomial 139, [32, 119, 90, 20, 102], ⟨47, true, (36979/200000)⟩⟩, ⟨.polynomial 139, [60, 103, 33, 120, 21], ⟨14, false, (623269/1000000)⟩⟩]
def state37 : List Endpoint := [⟨14, false, (623269/1000000)⟩, ⟨47, true, (36979/200000)⟩, ⟨138, true, (73499/250000)⟩, ⟨356, true, (9141/40000)⟩, ⟨358, true, (43187/250000)⟩, ⟨269, true, (175551/1000000)⟩, ⟨126, true, (2433/15625)⟩, ⟨46, true, (89647/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 140, [86, 120, 22, 17, 103], ⟨347, true, (256759/1000000)⟩⟩, ⟨.polynomial 20, [87, 12, 36, 125, 101], ⟨248, true, (21987/125000)⟩⟩, ⟨.polynomial 141, [25, 13, 0, 15, 105], ⟨148, true, (316431/1000000)⟩⟩, ⟨.polynomial 142, [39, 121, 137, 6, 84], ⟨357, true, (176419/1000000)⟩⟩, ⟨.polynomial 24, [35, 17, 137, 129, 83], ⟨14, true, (298701/1000000)⟩⟩, ⟨.polynomial 24, [36, 18, 138, 130, 5], ⟨139, true, (53337/200000)⟩⟩, ⟨.polynomial 143, [13, 134, 32, 135, 101], ⟨26, true, (61541/500000)⟩⟩, ⟨.polynomial 27, [142, 17, 33, 130, 75], ⟨16, true, (52689/250000)⟩⟩]
def state38 : List Endpoint := [⟨16, true, (52689/250000)⟩, ⟨26, true, (61541/500000)⟩, ⟨139, true, (53337/200000)⟩, ⟨14, true, (298701/1000000)⟩, ⟨357, true, (176419/1000000)⟩, ⟨148, true, (316431/1000000)⟩, ⟨248, true, (21987/125000)⟩, ⟨347, true, (256759/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 144, [143, 17, 34, 99, 76], ⟨69, true, (264391/1000000)⟩⟩, ⟨.polynomial 145, [141, 21, 0, 72, 58], ⟨46, true, (183249/1000000)⟩⟩, ⟨.polynomial 146, [84, 22, 101, 73, 59], ⟨346, true, (44943/250000)⟩⟩, ⟨.polynomial 147, [41, 138, 145, 35, 43], ⟨27, true, (129829/500000)⟩⟩, ⟨.polynomial 148, [13, 139, 146, 34, 108], ⟨457, true, (25667/200000)⟩⟩, ⟨.polynomial 149, [73, 34, 1, 129, 32], ⟨79, false, (189013/500000)⟩⟩, ⟨.polynomial 150, [44, 135, 59, 13, 72], ⟨47, true, (94633/500000)⟩⟩, ⟨.polynomial 91, [45, 77, 60, 98, 73], ⟨79, true, (185993/1000000)⟩⟩]
def state39 : List Endpoint := [⟨79, true, (185993/1000000)⟩, ⟨47, true, (94633/500000)⟩, ⟨79, false, (189013/500000)⟩, ⟨457, true, (25667/200000)⟩, ⟨27, true, (129829/500000)⟩, ⟨346, true, (44943/250000)⟩, ⟨46, true, (183249/1000000)⟩, ⟨69, true, (264391/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨79, true, (185993/1000000)⟩, ⟨47, true, (94633/500000)⟩, ⟨79, false, (189013/500000)⟩, ⟨457, true, (25667/200000)⟩, ⟨346, true, (44943/250000)⟩, ⟨46, true, (183249/1000000)⟩, ⟨16, true, (52689/250000)⟩, ⟨26, true, (61541/500000)⟩, ⟨139, true, (53337/200000)⟩, ⟨14, true, (298701/1000000)⟩, ⟨357, true, (176419/1000000)⟩, ⟨148, true, (316431/1000000)⟩, ⟨248, true, (21987/125000)⟩, ⟨138, true, (73499/250000)⟩, ⟨356, true, (9141/40000)⟩, ⟨269, true, (175551/1000000)⟩, ⟨126, true, (2433/15625)⟩, ⟨15, true, (169613/1000000)⟩, ⟨156, true, (399131/1000000)⟩, ⟨489, true, (74531/200000)⟩, ⟨469, true, (467541/1000000)⟩, ⟨149, true, (15517/50000)⟩, ⟨145, true, (157777/500000)⟩, ⟨359, true, (85131/200000)⟩, ⟨349, true, (6221/12500)⟩, ⟨289, true, (140513/250000)⟩, ⟨278, true, (410441/1000000)⟩, ⟨279, false, (176377/500000)⟩, ⟨247, true, (410799/1000000)⟩, ⟨124, true, (14521/25000)⟩, ⟨237, true, (336641/1000000)⟩, ⟨58, true, (17227/31250)⟩, ⟨56, true, (40563/100000)⟩, ⟨45, true, (39259/100000)⟩, ⟨38, true, (313499/1000000)⟩, ⟨67, false, (323811/1000000)⟩, ⟨37, true, (463271/1000000)⟩, ⟨13, true, (73793/200000)⟩, ⟨24, true, (385851/1000000)⟩, ⟨249, true, (93699/125000)⟩, ⟨35, true, (750491/1000000)⟩, ⟨167, true, (210677/1000000)⟩, ⟨367, true, (150641/1000000)⟩, ⟨137, true, (309741/1000000)⟩, ⟨127, true, (282121/1000000)⟩, ⟨247, false, (259671/500000)⟩, ⟨67, true, (21963/100000)⟩, ⟨17, true, (20251/125000)⟩, ⟨179, false, (118403/500000)⟩, ⟨689, false, (470507/1000000)⟩, ⟨679, false, (110877/500000)⟩, ⟨146, false, (486667/1000000)⟩, ⟨46, false, (172179/500000)⟩, ⟨679, true, (74871/500000)⟩, ⟨678, true, (109991/500000)⟩, ⟨137, false, (223709/500000)⟩, ⟨78, false, (508301/1000000)⟩, ⟨47, false, (374071/1000000)⟩, ⟨179, true, (6217/50000)⟩, ⟨468, true, (161651/1000000)⟩, ⟨278, false, (23913/40000)⟩, ⟨369, false, (56613/200000)⟩, ⟨368, false, (111459/500000)⟩, ⟨368, true, (127499/1000000)⟩, ⟨135, false, (82667/100000)⟩, ⟨134, false, (689671/1000000)⟩, ⟨345, true, (17333/100000)⟩, ⟨389, false, (560321/1000000)⟩, ⟨245, true, (45657/100000)⟩, ⟨25, true, (55607/125000)⟩, ⟨379, true, (79051/500000)⟩, ⟨178, true, (226599/1000000)⟩, ⟨234, true, (83237/500000)⟩, ⟨129, true, (150801/1000000)⟩, ⟨89, true, (25747/62500)⟩, ⟨478, false, (331203/1000000)⟩, ⟨589, false, (112781780029/200000000000)⟩, ⟨489, false, (32325157521/62500000000)⟩, ⟨145, false, (11098801653/25000000000)⟩, ⟨349, false, (29960677691/40000000000)⟩, ⟨289, false, (856553/1000000)⟩, ⟨128, false, (72900598119/100000000000)⟩, ⟨249, false, (856553/1000000)⟩, ⟨124, false, (780393/1000000)⟩, ⟨245, false, (313980635773/500000000000)⟩, ⟨123, false, (269843511147/500000000000)⟩, ⟨58, false, (205230155531/250000000000)⟩, ⟨45, false, (39563758823/62500000000)⟩, ⟨39, false, (12133529341/15625000000)⟩, ⟨13, false, (108269921319/200000000000)⟩, ⟨35, false, (167001/200000)⟩, ⟨28, false, (413475366047/1000000000000)⟩, ⟨25, false, (154419727287/250000000000)⟩, ⟨24, false, (581579450537/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13901198347/25000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 18, 19, 21, 22, 24, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 50, 51, 52, 53, 54, 55, 57, 58, 60, 61, 62, 65, 66, 67, 69, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 90, 91, 92, 93, 94, 96, 98, 99, 101, 102, 104, 105, 110, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 151, [111, 41, 47, 95, 35], ⟨157, true, (26759/250000)⟩⟩, ⟨.polynomial 152, [112, 54, 1, 96, 36], ⟨579, true, (12053/125000)⟩⟩, ⟨.polynomial 153, [32, 99, 30, 72, 29], ⟨347, true, (272869/1000000)⟩⟩, ⟨.polynomial 92, [31, 97, 29, 100, 30], ⟨478, true, (216511/1000000)⟩⟩, ⟨.polynomial 92, [31, 79, 32, 98, 30], ⟨479, false, (47893/250000)⟩⟩, ⟨.polynomial 28, [39, 24, 79, 106, 72], ⟨48, true, (138437/500000)⟩⟩, ⟨.polynomial 30, [45, 100, 31, 103, 83], ⟨279, true, (235851/1000000)⟩⟩, ⟨.polynomial 31, [109, 39, 107, 40, 11, 24, 97], ⟨146, true, (350359/1000000)⟩⟩]
def state40 : List Endpoint := [⟨146, true, (350359/1000000)⟩, ⟨279, true, (235851/1000000)⟩, ⟨48, true, (138437/500000)⟩, ⟨479, false, (47893/250000)⟩, ⟨478, true, (216511/1000000)⟩, ⟨347, true, (272869/1000000)⟩, ⟨579, true, (12053/125000)⟩, ⟨157, true, (26759/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 154, [108, 39, 71, 25, 21, 40, 98], ⟨168, true, (115057/500000)⟩⟩, ⟨.polynomial 96, [30, 16, 82, 14, 48, 15, 92], ⟨69, true, (143397/500000)⟩⟩, ⟨.polynomial 155, [22, 0, 29, 17, 49, 119, 90], ⟨46, true, (193829/1000000)⟩⟩, ⟨.polynomial 97, [77, 120, 110, 123, 112, 43, 63], ⟨358, true, (90737/500000)⟩⟩, ⟨.polynomial 156, [9, 121, 8, 124, 113, 58, 64], ⟨378, true, (4787/25000)⟩⟩, ⟨.polynomial 98, [114, 3, 32, 125, 37, 122, 65], ⟨389, true, (312503/1000000)⟩⟩, ⟨.polynomial 99, [115, 14, 33, 50, 0, 15, 93], ⟨78, true, (332547/1000000)⟩⟩, ⟨.polynomial 157, [83, 124, 120, 9, 121, 46, 106], ⟨456, true, (903/3125)⟩⟩]
def state41 : List Endpoint := [⟨456, true, (903/3125)⟩, ⟨78, true, (332547/1000000)⟩, ⟨389, true, (312503/1000000)⟩, ⟨378, true, (4787/25000)⟩, ⟨358, true, (90737/500000)⟩, ⟨46, true, (193829/1000000)⟩, ⟨69, true, (143397/500000)⟩, ⟨168, true, (115057/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 158, [122, 1, 119, 10, 44, 125, 107], ⟨467, true, (22947/100000)⟩⟩, ⟨.polynomial 100, [54, 56, 25, 55, 127, 89, 100], ⟨39, true, (253049/500000)⟩⟩, ⟨.polynomial 103, [119, 33, 37, 126, 4, 124, 97], ⟨268, true, (106867/1000000)⟩⟩, ⟨.polynomial 104, [28, 42, 40, 59, 129, 85, 83], ⟨49, true, (455043/1000000)⟩⟩, ⟨.polynomial 105, [41, 132, 130, 24, 0, 120, 81], ⟨14, true, (310527/1000000)⟩⟩, ⟨.polynomial 40, [42, 129, 94, 25, 60, 121, 104], ⟨369, true, (161051/1000000)⟩⟩, ⟨.polynomial 107, [34, 0, 41, 130, 61, 85, 102], ⟨346, true, (18511/100000)⟩⟩, ⟨.polynomial 159, [2, 93, 44, 59, 133, 20, 78], ⟨49, true, (487783/1000000)⟩⟩]
def state42 : List Endpoint := [⟨49, true, (487783/1000000)⟩, ⟨346, true, (18511/100000)⟩, ⟨369, true, (161051/1000000)⟩, ⟨14, true, (310527/1000000)⟩, ⟨49, true, (455043/1000000)⟩, ⟨268, true, (106867/1000000)⟩, ⟨39, true, (253049/500000)⟩, ⟨467, true, (22947/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 108, [41, 94, 120, 60, 134, 34, 79], ⟨59, true, (1929/10000)⟩⟩, ⟨.polynomial 41, [94, 123, 129, 4, 136, 54, 103], ⟨27, true, (139957/500000)⟩⟩, ⟨.polynomial 109, [66, 37, 14, 5, 60, 48, 91], ⟨58, true, (142371/250000)⟩⟩, ⟨.polynomial 42, [59, 125, 122, 6, 138, 19, 105], ⟨67, true, (44683/200000)⟩⟩, ⟨.polynomial 111, [141, 48, 101, 17, 138, 134, 79], ⟨29, true, (167177/1000000)⟩⟩, ⟨.polynomial 112, [142, 126, 139, 57, 0, 127, 86], ⟨129, true, (33363/200000)⟩⟩, ⟨.polynomial 43, [70, 128, 47, 27, 67, 33, 94], ⟨47, true, (39539/200000)⟩⟩, ⟨.polynomial 113, [71, 27, 19, 0, 65, 34, 117], ⟨347, true, (36331/125000)⟩⟩]
def state43 : List Endpoint := [⟨347, true, (36331/125000)⟩, ⟨47, true, (39539/200000)⟩, ⟨129, true, (33363/200000)⟩, ⟨29, true, (167177/1000000)⟩, ⟨67, true, (44683/200000)⟩, ⟨58, true, (142371/250000)⟩, ⟨27, true, (139957/500000)⟩, ⟨59, true, (1929/10000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨347, true, (36331/125000)⟩, ⟨47, true, (39539/200000)⟩, ⟨129, true, (33363/200000)⟩, ⟨67, true, (44683/200000)⟩, ⟨58, true, (142371/250000)⟩, ⟨27, true, (139957/500000)⟩, ⟨59, true, (1929/10000)⟩, ⟨49, true, (487783/1000000)⟩, ⟨346, true, (18511/100000)⟩, ⟨369, true, (161051/1000000)⟩, ⟨14, true, (310527/1000000)⟩, ⟨268, true, (106867/1000000)⟩, ⟨39, true, (253049/500000)⟩, ⟨467, true, (22947/100000)⟩, ⟨456, true, (903/3125)⟩, ⟨389, true, (312503/1000000)⟩, ⟨378, true, (4787/25000)⟩, ⟨358, true, (90737/500000)⟩, ⟨46, true, (193829/1000000)⟩, ⟨69, true, (143397/500000)⟩, ⟨168, true, (115057/500000)⟩, ⟨146, true, (350359/1000000)⟩, ⟨279, true, (235851/1000000)⟩, ⟨48, true, (138437/500000)⟩, ⟨479, false, (47893/250000)⟩, ⟨478, true, (216511/1000000)⟩, ⟨579, true, (12053/125000)⟩, ⟨157, true, (26759/250000)⟩, ⟨79, false, (189013/500000)⟩, ⟨457, true, (25667/200000)⟩, ⟨16, true, (52689/250000)⟩, ⟨26, true, (61541/500000)⟩, ⟨357, true, (176419/1000000)⟩, ⟨148, true, (316431/1000000)⟩, ⟨248, true, (21987/125000)⟩, ⟨138, true, (73499/250000)⟩, ⟨356, true, (9141/40000)⟩, ⟨269, true, (175551/1000000)⟩, ⟨126, true, (2433/15625)⟩, ⟨15, true, (169613/1000000)⟩, ⟨156, true, (399131/1000000)⟩, ⟨489, true, (74531/200000)⟩, ⟨469, true, (467541/1000000)⟩, ⟨149, true, (15517/50000)⟩, ⟨278, true, (410441/1000000)⟩, ⟨124, true, (14521/25000)⟩, ⟨237, true, (336641/1000000)⟩, ⟨56, true, (40563/100000)⟩, ⟨38, true, (313499/1000000)⟩, ⟨13, true, (73793/200000)⟩, ⟨249, true, (93699/125000)⟩, ⟨35, true, (750491/1000000)⟩, ⟨167, true, (210677/1000000)⟩, ⟨367, true, (150641/1000000)⟩, ⟨137, true, (309741/1000000)⟩, ⟨127, true, (282121/1000000)⟩, ⟨247, false, (259671/500000)⟩, ⟨179, false, (118403/500000)⟩, ⟨689, false, (470507/1000000)⟩, ⟨679, false, (110877/500000)⟩, ⟨146, false, (486667/1000000)⟩, ⟨679, true, (74871/500000)⟩, ⟨678, true, (109991/500000)⟩, ⟨137, false, (223709/500000)⟩, ⟨78, false, (508301/1000000)⟩, ⟨47, false, (374071/1000000)⟩, ⟨179, true, (6217/50000)⟩, ⟨468, true, (161651/1000000)⟩, ⟨278, false, (23913/40000)⟩, ⟨368, false, (111459/500000)⟩, ⟨134, false, (689671/1000000)⟩, ⟨379, true, (79051/500000)⟩, ⟨178, true, (226599/1000000)⟩, ⟨589, false, (112781780029/200000000000)⟩, ⟨489, false, (32325157521/62500000000)⟩, ⟨145, false, (11098801653/25000000000)⟩, ⟨349, false, (29960677691/40000000000)⟩, ⟨128, false, (72900598119/100000000000)⟩, ⟨249, false, (856553/1000000)⟩, ⟨124, false, (780393/1000000)⟩, ⟨245, false, (313980635773/500000000000)⟩, ⟨123, false, (269843511147/500000000000)⟩, ⟨58, false, (205230155531/250000000000)⟩, ⟨45, false, (39563758823/62500000000)⟩, ⟨39, false, (12133529341/15625000000)⟩, ⟨13, false, (108269921319/200000000000)⟩, ⟨35, false, (167001/200000)⟩, ⟨28, false, (413475366047/1000000000000)⟩, ⟨25, false, (154419727287/250000000000)⟩, ⟨24, false, (581579450537/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13901198347/25000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 34, 35, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 58, 61, 62, 64, 66, 69, 71, 72, 73, 74, 75, 76, 77, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 97, 102, 103, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 114, [49, 93, 106, 0, 12, 94, 65], ⟨139, true, (144907/500000)⟩⟩, ⟨.polynomial 160, [31, 94, 20, 95, 107, 14, 66], ⟨169, true, (45187/250000)⟩⟩, ⟨.polynomial 161, [22, 31, 69, 29, 35, 93, 62], ⟨578, true, (156703/1000000)⟩⟩, ⟨.polynomial 44, [20, 33, 7, 99, 51, 43, 89], ⟨168, true, (259083/1000000)⟩⟩, ⟨.polynomial 162, [27, 2, 45, 34, 11, 0, 64], ⟨89, true, (52389/100000)⟩⟩, ⟨.polynomial 115, [48, 16, 7, 72, 55, 1, 84], ⟨689, true, (325909/1000000)⟩⟩, ⟨.polynomial 163, [103, 25, 29, 15, 54, 48, 64], ⟨34, true, (231491/500000)⟩⟩, ⟨.polynomial 116, [104, 44, 41, 16, 110, 49, 65], ⟨234, true, (4683/25000)⟩⟩]
def state44 : List Endpoint := [⟨234, true, (4683/25000)⟩, ⟨34, true, (231491/500000)⟩, ⟨689, true, (325909/1000000)⟩, ⟨89, true, (52389/100000)⟩, ⟨168, true, (259083/1000000)⟩, ⟨578, true, (156703/1000000)⟩, ⟨169, true, (45187/250000)⟩, ⟨139, true, (144907/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 164, [1, 80, 18, 24, 57, 33, 78], ⟨78, true, (177081/500000)⟩⟩, ⟨.polynomial 45, [54, 99, 52, 53, 11, 34, 87], ⟨178, true, (126969/500000)⟩⟩, ⟨.polynomial 117, [3, 76, 20, 81, 59, 103, 80], ⟨79, true, (20441/100000)⟩⟩, ⟨.polynomial 165, [62, 101, 28, 0, 59, 37, 93], ⟨379, true, (167031/1000000)⟩⟩, ⟨.polynomial 166, [33, 102, 8, 105, 79, 78, 71], ⟨148, true, (346229/1000000)⟩⟩, ⟨.polynomial 47, [44, 31, 115], ⟨24, true, (409911/1000000)⟩⟩, ⟨.polynomial 48, [19, 121, 114], ⟨25, true, (232957/500000)⟩⟩, ⟨.polynomial 49, [123, 33, 23], ⟨34, true, (471939/1000000)⟩⟩]
def state45 : List Endpoint := [⟨34, true, (471939/1000000)⟩, ⟨25, true, (232957/500000)⟩, ⟨24, true, (409911/1000000)⟩, ⟨148, true, (346229/1000000)⟩, ⟨379, true, (167031/1000000)⟩, ⟨79, true, (20441/100000)⟩, ⟨178, true, (126969/500000)⟩, ⟨78, true, (177081/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 50, [102, 124, 63], ⟨356, false, (2691/8000)⟩⟩, ⟨.polynomial 167, [103, 124, 49], ⟨37, false, (282793/500000)⟩⟩, ⟨.polynomial 51, [126, 48, 114], ⟨13, true, (99189/250000)⟩⟩, ⟨.polynomial 119, [127, 22, 72], ⟨37, true, (29191/62500)⟩⟩, ⟨.polynomial 168, [21, 9, 113], ⟨49, true, (99021/200000)⟩⟩, ⟨.polynomial 54, [128, 24, 112], ⟨56, true, (81883/200000)⟩⟩, ⟨.polynomial 169, [129, 13, 19], ⟨58, true, (120773/200000)⟩⟩, ⟨.polynomial 170, [87, 51, 113], ⟨89, false, (793327/1000000)⟩⟩]
def state46 : List Endpoint := [⟨89, false, (793327/1000000)⟩, ⟨58, true, (120773/200000)⟩, ⟨56, true, (81883/200000)⟩, ⟨49, true, (99021/200000)⟩, ⟨37, true, (29191/62500)⟩, ⟨13, true, (99189/250000)⟩, ⟨37, false, (282793/500000)⟩, ⟨356, false, (2691/8000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 57, [126, 125, 38], ⟨245, true, (5937/12500)⟩⟩, ⟨.polynomial 120, [127, 63, 46], ⟨124, true, (599071/1000000)⟩⟩, ⟨.polynomial 58, [128, 125, 39], ⟨247, true, (41547/100000)⟩⟩, ⟨.polynomial 121, [0, 105, 120], ⟨279, false, (348083/1000000)⟩⟩, ⟨.polynomial 122, [128, 83, 55], ⟨125, true, (482157/1000000)⟩⟩, ⟨.polynomial 62, [128, 40, 91], ⟨278, true, (419849/1000000)⟩⟩, ⟨.polynomial 63, [41, 67, 24], ⟨289, true, (608327/1000000)⟩⟩, ⟨.polynomial 171, [99, 3, 121], ⟨289, false, (213227/250000)⟩⟩]
def state47 : List Endpoint := [⟨289, false, (213227/250000)⟩, ⟨289, true, (608327/1000000)⟩, ⟨278, true, (419849/1000000)⟩, ⟨125, true, (482157/1000000)⟩, ⟨279, false, (348083/1000000)⟩, ⟨247, true, (41547/100000)⟩, ⟨124, true, (599071/1000000)⟩, ⟨245, true, (5937/12500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨289, false, (213227/250000)⟩, ⟨289, true, (608327/1000000)⟩, ⟨278, true, (419849/1000000)⟩, ⟨125, true, (482157/1000000)⟩, ⟨247, true, (41547/100000)⟩, ⟨124, true, (599071/1000000)⟩, ⟨245, true, (5937/12500)⟩, ⟨89, false, (793327/1000000)⟩, ⟨58, true, (120773/200000)⟩, ⟨56, true, (81883/200000)⟩, ⟨49, true, (99021/200000)⟩, ⟨37, true, (29191/62500)⟩, ⟨13, true, (99189/250000)⟩, ⟨37, false, (282793/500000)⟩, ⟨356, false, (2691/8000)⟩, ⟨34, true, (471939/1000000)⟩, ⟨25, true, (232957/500000)⟩, ⟨24, true, (409911/1000000)⟩, ⟨148, true, (346229/1000000)⟩, ⟨379, true, (167031/1000000)⟩, ⟨178, true, (126969/500000)⟩, ⟨234, true, (4683/25000)⟩, ⟨89, true, (52389/100000)⟩, ⟨168, true, (259083/1000000)⟩, ⟨578, true, (156703/1000000)⟩, ⟨139, true, (144907/500000)⟩, ⟨347, true, (36331/125000)⟩, ⟨47, true, (39539/200000)⟩, ⟨67, true, (44683/200000)⟩, ⟨27, true, (139957/500000)⟩, ⟨59, true, (1929/10000)⟩, ⟨346, true, (18511/100000)⟩, ⟨369, true, (161051/1000000)⟩, ⟨14, true, (310527/1000000)⟩, ⟨268, true, (106867/1000000)⟩, ⟨467, true, (22947/100000)⟩, ⟨456, true, (903/3125)⟩, ⟨389, true, (312503/1000000)⟩, ⟨378, true, (4787/25000)⟩, ⟨358, true, (90737/500000)⟩, ⟨46, true, (193829/1000000)⟩, ⟨279, true, (235851/1000000)⟩, ⟨479, false, (47893/250000)⟩, ⟨478, true, (216511/1000000)⟩, ⟨579, true, (12053/125000)⟩, ⟨157, true, (26759/250000)⟩, ⟨457, true, (25667/200000)⟩, ⟨26, true, (61541/500000)⟩, ⟨357, true, (176419/1000000)⟩, ⟨138, true, (73499/250000)⟩, ⟨356, true, (9141/40000)⟩, ⟨126, true, (2433/15625)⟩, ⟨15, true, (169613/1000000)⟩, ⟨149, true, (15517/50000)⟩, ⟨237, true, (336641/1000000)⟩, ⟨38, true, (313499/1000000)⟩, ⟨249, true, (93699/125000)⟩, ⟨35, true, (750491/1000000)⟩, ⟨167, true, (210677/1000000)⟩, ⟨367, true, (150641/1000000)⟩, ⟨137, true, (309741/1000000)⟩, ⟨247, false, (259671/500000)⟩, ⟨179, false, (118403/500000)⟩, ⟨689, false, (470507/1000000)⟩, ⟨146, false, (486667/1000000)⟩, ⟨679, true, (74871/500000)⟩, ⟨137, false, (223709/500000)⟩, ⟨368, false, (111459/500000)⟩, ⟨589, false, (112781780029/200000000000)⟩, ⟨489, false, (32325157521/62500000000)⟩, ⟨145, false, (11098801653/25000000000)⟩, ⟨349, false, (29960677691/40000000000)⟩, ⟨128, false, (72900598119/100000000000)⟩, ⟨249, false, (856553/1000000)⟩, ⟨124, false, (780393/1000000)⟩, ⟨245, false, (313980635773/500000000000)⟩, ⟨123, false, (269843511147/500000000000)⟩, ⟨58, false, (205230155531/250000000000)⟩, ⟨45, false, (39563758823/62500000000)⟩, ⟨39, false, (12133529341/15625000000)⟩, ⟨13, false, (108269921319/200000000000)⟩, ⟨35, false, (167001/200000)⟩, ⟨28, false, (413475366047/1000000000000)⟩, ⟨25, false, (154419727287/250000000000)⟩, ⟨24, false, (581579450537/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13901198347/25000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 27, 28, 29, 31, 32, 33, 35, 37, 38, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 54, 56, 57, 58, 59, 61, 63, 64, 67, 68, 70, 71, 75, 78, 80, 82, 83, 84, 85, 86, 88, 89, 90, 92, 93, 95, 101, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 123, [26, 19, 88], ⟨349, true, (550679/1000000)⟩⟩, ⟨.polynomial 172, [49, 61, 46], ⟨135, true, (148299/250000)⟩⟩, ⟨.polynomial 124, [50, 21, 46], ⟨359, true, (219937/500000)⟩⟩, ⟨.polynomial 125, [69, 22, 65], ⟨139, false, (517193/1000000)⟩⟩, ⟨.polynomial 126, [71, 36, 67], ⟨389, false, (266187/500000)⟩⟩, ⟨.polynomial 64, [51, 94, 50], ⟨145, true, (328371/1000000)⟩⟩, ⟨.polynomial 65, [49, 94, 91], ⟨489, true, (402511/1000000)⟩⟩, ⟨.polynomial 127, [52, 93, 65], ⟨156, true, (410713/1000000)⟩⟩]
def state48 : List Endpoint := [⟨156, true, (410713/1000000)⟩, ⟨489, true, (402511/1000000)⟩, ⟨145, true, (328371/1000000)⟩, ⟨389, false, (266187/500000)⟩, ⟨139, false, (517193/1000000)⟩, ⟨359, true, (219937/500000)⟩, ⟨135, true, (148299/250000)⟩, ⟨349, true, (550679/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 173, [53, 32, 28], ⟨158, true, (517677/1000000)⟩⟩, ⟨.polynomial 174, [95, 53, 74], ⟨569, true, (169583/500000)⟩⟩, ⟨.polynomial 175, [94, 38, 45], ⟨45, true, (85861/200000)⟩⟩, ⟨.polynomial 129, [47, 25], ⟨345, true, (96973/500000)⟩⟩, ⟨.polynomial 176, [30, 76], ⟨468, true, (181519/1000000)⟩⟩, ⟨.polynomial 70, [7], ⟨134, false, (671629/1000000)⟩⟩, ⟨.polynomial 130, [2], ⟨135, false, (403027/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [99, 112, 55, 62, 70, 113, 107], ⟨368, true, (128259/1000000)⟩⟩]
def state49 : List Endpoint := [⟨368, true, (128259/1000000)⟩, ⟨135, false, (403027/500000)⟩, ⟨134, false, (671629/1000000)⟩, ⟨468, true, (181519/1000000)⟩, ⟨345, true, (96973/500000)⟩, ⟨45, true, (85861/200000)⟩, ⟨569, true, (169583/500000)⟩, ⟨158, true, (517677/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [99, 111, 118, 45, 5, 22], ⟨457, true, (136149/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [99, 51, 117, 64, 50, 22, 35], ⟨146, true, (193027/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [100, 52, 118, 65, 45, 22, 61], ⟨467, true, (126139/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [101, 53, 119, 66, 29, 75, 12], ⟨469, true, (504509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [101, 70, 29, 123, 32, 72], ⟨16, true, (106713/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [102, 71, 30, 124, 102], ⟨356, false, (33259/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [103, 72, 31, 125, 101, 19], ⟨369, false, (130157/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [104, 73, 32, 126, 124, 48, 110], ⟨169, true, (379/2000)⟩⟩]
def state50 : List Endpoint := [⟨169, true, (379/2000)⟩, ⟨369, false, (130157/500000)⟩, ⟨356, false, (33259/100000)⟩, ⟨16, true, (106713/500000)⟩, ⟨469, true, (504509/1000000)⟩, ⟨467, true, (126139/500000)⟩, ⟨146, true, (193027/500000)⟩, ⟨457, true, (136149/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [105, 72, 126, 35, 105], ⟨57, false, (19153/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [105, 116, 4, 128, 82, 23], ⟨356, true, (46167/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [106, 117, 5, 129, 34, 65, 17], ⟨568, true, (62359/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [40, 86, 55, 130, 108, 2], ⟨56, false, (506799/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [106, 11, 130, 55, 129, 81, 115], ⟨179, true, (12493/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [1, 115, 57, 131, 107, 69], ⟨47, false, (45641/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [2, 116, 58, 132, 107, 130], ⟨78, false, (50257/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [3, 117, 59, 133, 88, 5], ⟨357, true, (180077/1000000)⟩⟩]
def state51 : List Endpoint := [⟨357, true, (180077/1000000)⟩, ⟨78, false, (50257/100000)⟩, ⟨47, false, (45641/125000)⟩, ⟨179, true, (12493/100000)⟩, ⟨56, false, (506799/1000000)⟩, ⟨568, true, (62359/200000)⟩, ⟨356, true, (46167/200000)⟩, ⟨57, false, (19153/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨357, true, (180077/1000000)⟩, ⟨78, false, (50257/100000)⟩, ⟨47, false, (45641/125000)⟩, ⟨179, true, (12493/100000)⟩, ⟨56, false, (506799/1000000)⟩, ⟨568, true, (62359/200000)⟩, ⟨356, true, (46167/200000)⟩, ⟨169, true, (379/2000)⟩, ⟨369, false, (130157/500000)⟩, ⟨356, false, (33259/100000)⟩, ⟨16, true, (106713/500000)⟩, ⟨469, true, (504509/1000000)⟩, ⟨467, true, (126139/500000)⟩, ⟨146, true, (193027/500000)⟩, ⟨457, true, (136149/1000000)⟩, ⟨368, true, (128259/1000000)⟩, ⟨135, false, (403027/500000)⟩, ⟨134, false, (671629/1000000)⟩, ⟨468, true, (181519/1000000)⟩, ⟨345, true, (96973/500000)⟩, ⟨45, true, (85861/200000)⟩, ⟨569, true, (169583/500000)⟩, ⟨156, true, (410713/1000000)⟩, ⟨489, true, (402511/1000000)⟩, ⟨389, false, (266187/500000)⟩, ⟨139, false, (517193/1000000)⟩, ⟨135, true, (148299/250000)⟩, ⟨349, true, (550679/1000000)⟩, ⟨289, false, (213227/250000)⟩, ⟨289, true, (608327/1000000)⟩, ⟨278, true, (419849/1000000)⟩, ⟨125, true, (482157/1000000)⟩, ⟨247, true, (41547/100000)⟩, ⟨124, true, (599071/1000000)⟩, ⟨89, false, (793327/1000000)⟩, ⟨58, true, (120773/200000)⟩, ⟨56, true, (81883/200000)⟩, ⟨13, true, (99189/250000)⟩, ⟨34, true, (471939/1000000)⟩, ⟨25, true, (232957/500000)⟩, ⟨24, true, (409911/1000000)⟩, ⟨148, true, (346229/1000000)⟩, ⟨379, true, (167031/1000000)⟩, ⟨178, true, (126969/500000)⟩, ⟨234, true, (4683/25000)⟩, ⟨89, true, (52389/100000)⟩, ⟨168, true, (259083/1000000)⟩, ⟨139, true, (144907/500000)⟩, ⟨347, true, (36331/125000)⟩, ⟨47, true, (39539/200000)⟩, ⟨67, true, (44683/200000)⟩, ⟨59, true, (1929/10000)⟩, ⟨346, true, (18511/100000)⟩, ⟨369, true, (161051/1000000)⟩, ⟨14, true, (310527/1000000)⟩, ⟨268, true, (106867/1000000)⟩, ⟨456, true, (903/3125)⟩, ⟨389, true, (312503/1000000)⟩, ⟨378, true, (4787/25000)⟩, ⟨46, true, (193829/1000000)⟩, ⟨279, true, (235851/1000000)⟩, ⟨479, false, (47893/250000)⟩, ⟨478, true, (216511/1000000)⟩, ⟨157, true, (26759/250000)⟩, ⟨138, true, (73499/250000)⟩, ⟨126, true, (2433/15625)⟩, ⟨237, true, (336641/1000000)⟩, ⟨249, true, (93699/125000)⟩, ⟨35, true, (750491/1000000)⟩, ⟨247, false, (259671/500000)⟩, ⟨589, false, (112781780029/200000000000)⟩, ⟨489, false, (32325157521/62500000000)⟩, ⟨145, false, (11098801653/25000000000)⟩, ⟨349, false, (29960677691/40000000000)⟩, ⟨128, false, (72900598119/100000000000)⟩, ⟨249, false, (856553/1000000)⟩, ⟨124, false, (780393/1000000)⟩, ⟨245, false, (313980635773/500000000000)⟩, ⟨123, false, (269843511147/500000000000)⟩, ⟨58, false, (205230155531/250000000000)⟩, ⟨39, false, (12133529341/15625000000)⟩, ⟨35, false, (167001/200000)⟩, ⟨28, false, (413475366047/1000000000000)⟩, ⟨24, false, (581579450537/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13901198347/25000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 69, 70, 72, 73, 74, 75, 77, 81, 83, 86, 88, 89, 93, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [4, 85, 50, 101, 37, 16, 90], ⟨137, false, (420353/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,6, false⟩, [5, 86, 51, 102, 103, 10], ⟨367, false, (193461/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [6, 87, 52, 103, 37, 7], ⟨578, true, (168027/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,9, false⟩, [7, 88, 53, 104, 54, 24], ⟨579, true, (24409/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [82, 94, 69, 102, 34, 62, 47], ⟨678, true, (48319/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [82, 61, 100, 101, 45, 44], ⟨26, true, (32427/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [83, 62, 101, 102, 39, 37], ⟨126, true, (2502/15625)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,4, false⟩, [76, 19, 100, 103, 90, 56], ⟨46, false, (10559/31250)⟩⟩]
def state52 : List Endpoint := [⟨46, false, (10559/31250)⟩, ⟨126, true, (2502/15625)⟩, ⟨26, true, (32427/250000)⟩, ⟨678, true, (48319/200000)⟩, ⟨579, true, (24409/250000)⟩, ⟨578, true, (168027/1000000)⟩, ⟨367, false, (193461/1000000)⟩, ⟨137, false, (420353/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [77, 20, 101, 104, 52, 74], ⟨236, true, (93827/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [78, 21, 102, 105, 85, 97], ⟨146, false, (96849/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [79, 22, 103, 106, 85, 71], ⟨469, false, (73011/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [80, 23, 104, 107, 85, 52, 54], ⟨168, false, (360443/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [81, 24, 105, 108, 40, 35, 96], ⟨689, false, (458711/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [88, 100, 73, 45, 110, 104, 70], ⟨378, true, (199469/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [87, 101, 56, 62, 51, 68, 114], ⟨17, true, (179223/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [87, 78, 103, 29, 53, 83, 52], ⟨37, true, (488983/1000000)⟩⟩]
def state53 : List Endpoint := [⟨37, true, (488983/1000000)⟩, ⟨17, true, (179223/1000000)⟩, ⟨378, true, (199469/1000000)⟩, ⟨689, false, (458711/1000000)⟩, ⟨168, false, (360443/1000000)⟩, ⟨469, false, (73011/125000)⟩, ⟨146, false, (96849/200000)⟩, ⟨236, true, (93827/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨37, true, (488983/1000000)⟩, ⟨17, true, (179223/1000000)⟩, ⟨378, true, (199469/1000000)⟩, ⟨689, false, (458711/1000000)⟩, ⟨168, false, (360443/1000000)⟩, ⟨469, false, (73011/125000)⟩, ⟨146, false, (96849/200000)⟩, ⟨236, true, (93827/1000000)⟩, ⟨46, false, (10559/31250)⟩, ⟨126, true, (2502/15625)⟩, ⟨26, true, (32427/250000)⟩, ⟨678, true, (48319/200000)⟩, ⟨579, true, (24409/250000)⟩, ⟨578, true, (168027/1000000)⟩, ⟨367, false, (193461/1000000)⟩, ⟨137, false, (420353/1000000)⟩, ⟨357, true, (180077/1000000)⟩, ⟨78, false, (50257/100000)⟩, ⟨47, false, (45641/125000)⟩, ⟨179, true, (12493/100000)⟩, ⟨356, true, (46167/200000)⟩, ⟨169, true, (379/2000)⟩, ⟨369, false, (130157/500000)⟩, ⟨356, false, (33259/100000)⟩, ⟨16, true, (106713/500000)⟩, ⟨469, true, (504509/1000000)⟩, ⟨467, true, (126139/500000)⟩, ⟨146, true, (193027/500000)⟩, ⟨457, true, (136149/1000000)⟩, ⟨368, true, (128259/1000000)⟩, ⟨135, false, (403027/500000)⟩, ⟨134, false, (671629/1000000)⟩, ⟨468, true, (181519/1000000)⟩, ⟨345, true, (96973/500000)⟩, ⟨45, true, (85861/200000)⟩, ⟨156, true, (410713/1000000)⟩, ⟨489, true, (402511/1000000)⟩, ⟨389, false, (266187/500000)⟩, ⟨139, false, (517193/1000000)⟩, ⟨135, true, (148299/250000)⟩, ⟨349, true, (550679/1000000)⟩, ⟨289, true, (608327/1000000)⟩, ⟨89, false, (793327/1000000)⟩, ⟨56, true, (81883/200000)⟩, ⟨379, true, (167031/1000000)⟩, ⟨178, true, (126969/500000)⟩, ⟨234, true, (4683/25000)⟩, ⟨89, true, (52389/100000)⟩, ⟨168, true, (259083/1000000)⟩, ⟨139, true, (144907/500000)⟩, ⟨59, true, (1929/10000)⟩, ⟨346, true, (18511/100000)⟩, ⟨369, true, (161051/1000000)⟩, ⟨268, true, (106867/1000000)⟩, ⟨46, true, (193829/1000000)⟩, ⟨478, true, (216511/1000000)⟩, ⟨157, true, (26759/250000)⟩, ⟨138, true, (73499/250000)⟩, ⟨249, true, (93699/125000)⟩, ⟨589, false, (112781780029/200000000000)⟩, ⟨489, false, (32325157521/62500000000)⟩, ⟨145, false, (11098801653/25000000000)⟩, ⟨349, false, (29960677691/40000000000)⟩, ⟨249, false, (856553/1000000)⟩, ⟨124, false, (780393/1000000)⟩, ⟨58, false, (205230155531/250000000000)⟩, ⟨39, false, (12133529341/15625000000)⟩, ⟨35, false, (167001/200000)⟩, ⟨28, false, (413475366047/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13901198347/25000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 45, 50, 52, 58, 59, 60, 61, 62, 63, 67, 68, 69, 71, 75, 78, 79, 80, 83, 86, 87, 88, 89, 91, 92, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 115, 116, 117, 118] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [61, 56, 73, 28, 54, 43, 24], ⟨67, true, (49/200)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [61, 70, 73, 56, 59, 42], ⟨279, true, (61043/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [61, 71, 14, 15, 41, 59, 51], ⟨137, true, (340571/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [62, 72, 15, 16, 23, 32, 55], ⟨367, true, (77473/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [63, 73, 16, 17, 39, 52, 25], ⟨167, true, (23803/100000)⟩⟩, ⟨.polynomial 71, [15, 59, 85], ⟨24, true, (416537/1000000)⟩⟩, ⟨.polynomial 131, [6, 89, 22], ⟨35, true, (38103/50000)⟩⟩, ⟨.polynomial 131, [74, 90, 23], ⟨37, false, (70241/125000)⟩⟩]
def state54 : List Endpoint := [⟨37, false, (70241/125000)⟩, ⟨35, true, (38103/50000)⟩, ⟨24, true, (416537/1000000)⟩, ⟨167, true, (23803/100000)⟩, ⟨367, true, (77473/500000)⟩, ⟨137, true, (340571/1000000)⟩, ⟨279, true, (61043/250000)⟩, ⟨67, true, (49/200)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 131, [75, 8, 91], ⟨357, false, (126511/500000)⟩⟩, ⟨.polynomial 73, [93, 33, 84], ⟨13, true, (199713/500000)⟩⟩, ⟨.polynomial 74, [94, 9, 6], ⟨37, true, (246473/500000)⟩⟩, ⟨.polynomial 74, [3, 95, 7], ⟨67, false, (156991/500000)⟩⟩, ⟨.polynomial 4, [96, 93, 41], ⟨38, true, (314259/1000000)⟩⟩, ⟨.polynomial 76, [96, 12, 83], ⟨56, true, (431/1000)⟩⟩, ⟨.polynomial 133, [21, 92, 10], ⟨237, true, (341773/1000000)⟩⟩, ⟨.polynomial 134, [95, 24, 42], ⟨124, true, (319591/500000)⟩⟩]
def state55 : List Endpoint := [⟨124, true, (319591/500000)⟩, ⟨237, true, (341773/1000000)⟩, ⟨56, true, (431/1000)⟩, ⟨38, true, (314259/1000000)⟩, ⟨67, false, (156991/500000)⟩, ⟨37, true, (246473/500000)⟩, ⟨13, true, (199713/500000)⟩, ⟨357, false, (126511/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 77, [96, 94, 42], ⟨247, true, (219139/500000)⟩⟩, ⟨.polynomial 78, [0, 15, 89], ⟨249, true, (15509/20000)⟩⟩, ⟨.polynomial 78, [81, 1, 90], ⟨279, false, (13011/40000)⟩⟩, ⟨.polynomial 79, [97, 72, 30], ⟨278, true, (220731/500000)⟩⟩, ⟨.polynomial 82, [36, 64, 32], ⟨359, true, (55593/125000)⟩⟩, ⟨.polynomial 84, [94, 93, 40], ⟨149, true, (31093/100000)⟩⟩, ⟨.polynomial 9, [78, 92, 17], ⟨156, true, (219033/500000)⟩⟩, ⟨.polynomial 86, [16, 105, 13, 73, 89], ⟨15, true, (38097/200000)⟩⟩]
def state56 : List Endpoint := [⟨15, true, (38097/200000)⟩, ⟨156, true, (219033/500000)⟩, ⟨149, true, (31093/100000)⟩, ⟨359, true, (55593/125000)⟩, ⟨278, true, (220731/500000)⟩, ⟨279, false, (13011/40000)⟩, ⟨249, true, (15509/20000)⟩, ⟨247, true, (219139/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨15, true, (38097/200000)⟩, ⟨156, true, (219033/500000)⟩, ⟨149, true, (31093/100000)⟩, ⟨359, true, (55593/125000)⟩, ⟨278, true, (220731/500000)⟩, ⟨279, false, (13011/40000)⟩, ⟨249, true, (15509/20000)⟩, ⟨247, true, (219139/500000)⟩, ⟨124, true, (319591/500000)⟩, ⟨237, true, (341773/1000000)⟩, ⟨56, true, (431/1000)⟩, ⟨38, true, (314259/1000000)⟩, ⟨67, false, (156991/500000)⟩, ⟨37, true, (246473/500000)⟩, ⟨357, false, (126511/500000)⟩, ⟨37, false, (70241/125000)⟩, ⟨35, true, (38103/50000)⟩, ⟨24, true, (416537/1000000)⟩, ⟨167, true, (23803/100000)⟩, ⟨367, true, (77473/500000)⟩, ⟨137, true, (340571/1000000)⟩, ⟨17, true, (179223/1000000)⟩, ⟨378, true, (199469/1000000)⟩, ⟨689, false, (458711/1000000)⟩, ⟨168, false, (360443/1000000)⟩, ⟨469, false, (73011/125000)⟩, ⟨146, false, (96849/200000)⟩, ⟨46, false, (10559/31250)⟩, ⟨367, false, (193461/1000000)⟩, ⟨137, false, (420353/1000000)⟩, ⟨78, false, (50257/100000)⟩, ⟨47, false, (45641/125000)⟩, ⟨179, true, (12493/100000)⟩, ⟨169, true, (379/2000)⟩, ⟨369, false, (130157/500000)⟩, ⟨356, false, (33259/100000)⟩, ⟨469, true, (504509/1000000)⟩, ⟨146, true, (193027/500000)⟩, ⟨368, true, (128259/1000000)⟩, ⟨135, false, (403027/500000)⟩, ⟨134, false, (671629/1000000)⟩, ⟨468, true, (181519/1000000)⟩, ⟨345, true, (96973/500000)⟩, ⟨45, true, (85861/200000)⟩, ⟨489, true, (402511/1000000)⟩, ⟨389, false, (266187/500000)⟩, ⟨139, false, (517193/1000000)⟩, ⟨349, true, (550679/1000000)⟩, ⟨89, false, (793327/1000000)⟩, ⟨379, true, (167031/1000000)⟩, ⟨178, true, (126969/500000)⟩, ⟨234, true, (4683/25000)⟩, ⟨89, true, (52389/100000)⟩, ⟨346, true, (18511/100000)⟩, ⟨349, false, (29960677691/40000000000)⟩, ⟨249, false, (856553/1000000)⟩, ⟨124, false, (780393/1000000)⟩, ⟨58, false, (205230155531/250000000000)⟩, ⟨28, false, (413475366047/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13901198347/25000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29, 30, 32, 38, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 56, 57, 58, 60, 61, 62, 64, 66, 68, 69, 70, 71, 75, 86, 87, 88, 89, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 137, [27, 57, 43, 70, 10], ⟨48, false, (275469/500000)⟩⟩, ⟨.polynomial 177, [74, 21, 14, 65, 29], ⟨13, true, (80137/200000)⟩⟩, ⟨.polynomial 178, [0, 24, 13, 22, 17], ⟨138, true, (41587/125000)⟩⟩, ⟨.polynomial 139, [34, 59, 20, 65, 10], ⟨14, false, (561757/1000000)⟩⟩, ⟨.polynomial 140, [55, 65, 11, 51, 59], ⟨347, true, (302107/1000000)⟩⟩, ⟨.polynomial 20, [56, 49, 11, 70, 59], ⟨248, true, (39389/200000)⟩⟩, ⟨.polynomial 141, [14, 50, 0, 8, 61], ⟨148, true, (74371/200000)⟩⟩, ⟨.polynomial 179, [23, 67, 7, 10, 46], ⟨59, true, (7721/40000)⟩⟩]
def state57 : List Endpoint := [⟨59, true, (7721/40000)⟩, ⟨148, true, (74371/200000)⟩, ⟨248, true, (39389/200000)⟩, ⟨347, true, (302107/1000000)⟩, ⟨14, false, (561757/1000000)⟩, ⟨138, true, (41587/125000)⟩, ⟨13, true, (80137/200000)⟩, ⟨48, false, (275469/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 24, [6, 10, 79, 74, 54], ⟨14, true, (340873/1000000)⟩⟩, ⟨.polynomial 24, [7, 11, 80, 75, 5], ⟨139, true, (39229/125000)⟩⟩, ⟨.polynomial 180, [8, 60, 31, 7, 39], ⟨18, true, (76781/200000)⟩⟩, ⟨.polynomial 181, [8, 13, 1, 4, 51], ⟨189, true, (327777/1000000)⟩⟩, ⟨.polynomial 27, [85, 13, 22, 76, 47], ⟨16, true, (243011/1000000)⟩⟩, ⟨.polynomial 182, [0, 54, 83, 50, 37], ⟨46, true, (55497/250000)⟩⟩, ⟨.polynomial 183, [0, 47, 1, 50, 40], ⟨69, true, (6801/20000)⟩⟩, ⟨.polynomial 145, [85, 51, 0, 56, 38], ⟨46, true, (14803/62500)⟩⟩]
def state58 : List Endpoint := [⟨46, true, (14803/62500)⟩, ⟨69, true, (6801/20000)⟩, ⟨46, true, (55497/250000)⟩, ⟨16, true, (243011/1000000)⟩, ⟨189, true, (327777/1000000)⟩, ⟨18, true, (76781/200000)⟩, ⟨139, true, (39229/125000)⟩, ⟨14, true, (340873/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 184, [69, 49, 80, 52, 42], ⟨369, true, (16933/100000)⟩⟩, ⟨.polynomial 146, [55, 53, 0, 58, 40], ⟨346, true, (20807/100000)⟩⟩, ⟨.polynomial 147, [31, 86, 90, 27, 32], ⟨27, true, (153403/500000)⟩⟩, ⟨.polynomial 185, [0, 69, 40, 23, 49], ⟨127, true, (312453/1000000)⟩⟩, ⟨.polynomial 150, [33, 82, 41, 15, 49], ⟨47, true, (237867/1000000)⟩⟩, ⟨.polynomial 91, [34, 53, 42, 70, 50], ⟨79, true, (5443/25000)⟩⟩, ⟨.polynomial 186, [35, 81, 0, 44, 52], ⟨379, true, (177631/1000000)⟩⟩, ⟨.polynomial 153, [32, 84, 30, 0, 28], ⟨347, true, (168529/500000)⟩⟩]
def state59 : List Endpoint := [⟨347, true, (168529/500000)⟩, ⟨379, true, (177631/1000000)⟩, ⟨79, true, (5443/25000)⟩, ⟨47, true, (237867/1000000)⟩, ⟨127, true, (312453/1000000)⟩, ⟨27, true, (153403/500000)⟩, ⟨346, true, (20807/100000)⟩, ⟨369, true, (16933/100000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 92, [31, 83, 28, 85, 29], ⟨478, true, (31441/125000)⟩⟩, ⟨.polynomial 187, [5, 84, 29, 57, 30], ⟨178, true, (32361/125000)⟩⟩, ⟨.polynomial 28, [37, 70, 78, 91, 71], ⟨48, true, (329119/1000000)⟩⟩, ⟨.polynomial 28, [38, 71, 79, 92, 26], ⟨389, true, (318029/1000000)⟩⟩, ⟨.polynomial 188, [94, 100, 90, 44, 4, 28, 57], ⟨45, true, (444361/1000000)⟩⟩, ⟨.polynomial 189, [94, 21, 73, 45, 1, 0, 86], ⟨349, true, (113533/200000)⟩⟩, ⟨.polynomial 97, [72, 100, 93, 103, 95, 40, 57], ⟨358, true, (98803/500000)⟩⟩, ⟨.polynomial 190, [93, 104, 51, 15, 7, 18, 71], ⟨67, true, (127467/500000)⟩⟩]
def state60 : List Endpoint := [⟨67, true, (127467/500000)⟩, ⟨358, true, (98803/500000)⟩, ⟨349, true, (113533/200000)⟩, ⟨45, true, (444361/1000000)⟩, ⟨389, true, (318029/1000000)⟩, ⟨48, true, (329119/1000000)⟩, ⟨178, true, (32361/125000)⟩, ⟨478, true, (31441/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨67, true, (127467/500000)⟩, ⟨358, true, (98803/500000)⟩, ⟨349, true, (113533/200000)⟩, ⟨48, true, (329119/1000000)⟩, ⟨178, true, (32361/125000)⟩, ⟨478, true, (31441/125000)⟩, ⟨347, true, (168529/500000)⟩, ⟨379, true, (177631/1000000)⟩, ⟨79, true, (5443/25000)⟩, ⟨47, true, (237867/1000000)⟩, ⟨346, true, (20807/100000)⟩, ⟨46, true, (14803/62500)⟩, ⟨16, true, (243011/1000000)⟩, ⟨189, true, (327777/1000000)⟩, ⟨18, true, (76781/200000)⟩, ⟨139, true, (39229/125000)⟩, ⟨14, true, (340873/1000000)⟩, ⟨148, true, (74371/200000)⟩, ⟨248, true, (39389/200000)⟩, ⟨13, true, (80137/200000)⟩, ⟨149, true, (31093/100000)⟩, ⟨359, true, (55593/125000)⟩, ⟨249, true, (15509/20000)⟩, ⟨247, true, (219139/500000)⟩, ⟨124, true, (319591/500000)⟩, ⟨38, true, (314259/1000000)⟩, ⟨67, false, (156991/500000)⟩, ⟨37, true, (246473/500000)⟩, ⟨37, false, (70241/125000)⟩, ⟨35, true, (38103/50000)⟩, ⟨167, true, (23803/100000)⟩, ⟨367, true, (77473/500000)⟩, ⟨137, true, (340571/1000000)⟩, ⟨17, true, (179223/1000000)⟩, ⟨689, false, (458711/1000000)⟩, ⟨168, false, (360443/1000000)⟩, ⟨469, false, (73011/125000)⟩, ⟨146, false, (96849/200000)⟩, ⟨46, false, (10559/31250)⟩, ⟨367, false, (193461/1000000)⟩, ⟨137, false, (420353/1000000)⟩, ⟨78, false, (50257/100000)⟩, ⟨179, true, (12493/100000)⟩, ⟨369, false, (130157/500000)⟩, ⟨469, true, (504509/1000000)⟩, ⟨368, true, (128259/1000000)⟩, ⟨135, false, (403027/500000)⟩, ⟨134, false, (671629/1000000)⟩, ⟨468, true, (181519/1000000)⟩, ⟨489, true, (402511/1000000)⟩, ⟨89, false, (793327/1000000)⟩, ⟨249, false, (856553/1000000)⟩, ⟨28, false, (413475366047/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 14, 16, 19, 20, 21, 22, 23, 25, 26, 30, 34, 35, 38, 39, 40, 43, 44, 45, 47, 48, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 64, 66, 68, 70, 71, 72, 73, 76, 80, 87, 90, 91, 93, 94, 95, 96, 97, 99, 101, 102, 103, 104, 105] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 191, [20, 64, 15, 11, 2, 12, 47], ⟨69, true, (4489/12500)⟩⟩, ⟨.polynomial 156, [7, 62, 6, 65, 59, 1, 39], ⟨378, true, (232169/1000000)⟩⟩, ⟨.polynomial 98, [60, 1, 51, 66, 4, 63, 40], ⟨389, true, (182937/500000)⟩⟩, ⟨.polynomial 192, [35, 64, 7, 67, 1, 15, 29], ⟨138, true, (357247/1000000)⟩⟩, ⟨.polynomial 193, [60, 31, 5, 13, 62, 67, 45], ⟨345, true, (40391/200000)⟩⟩, ⟨.polynomial 194, [22, 32, 1, 14, 63, 38, 52], ⟨78, true, (212133/500000)⟩⟩, ⟨.polynomial 99, [64, 14, 55, 33, 3, 15, 47], ⟨349, true, (30413/50000)⟩⟩, ⟨.polynomial 158, [67, 1, 66, 10, 30, 68, 59], ⟨467, true, (4188/15625)⟩⟩]
def state61 : List Endpoint := [⟨467, true, (4188/15625)⟩, ⟨349, true, (30413/50000)⟩, ⟨78, true, (212133/500000)⟩, ⟨345, true, (40391/200000)⟩, ⟨138, true, (357247/1000000)⟩, ⟨389, true, (182937/500000)⟩, ⟨378, true, (232169/1000000)⟩, ⟨69, true, (4489/12500)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 195, [28, 33, 23, 11, 1, 22, 55], ⟨89, true, (161739/250000)⟩⟩, ⟨.polynomial 195, [56, 59, 29, 34, 24, 12, 2], ⟨18, false, (21821/40000)⟩⟩, ⟨.polynomial 33, [71, 32, 1, 70, 9, 28, 44], ⟨24, true, (442567/1000000)⟩⟩, ⟨.polynomial 196, [52, 62, 64, 0, 19, 29, 34], ⟨89, false, (395229/500000)⟩⟩, ⟨.polynomial 102, [65, 36, 25, 35, 54, 30, 63], ⟨178, true, (265839/1000000)⟩⟩, ⟨.polynomial 104, [29, 34, 33, 42, 75, 8, 59], ⟨49, true, (252669/500000)⟩⟩, ⟨.polynomial 197, [55, 61, 19, 33, 17, 46, 10], ⟨47, false, (348971/1000000)⟩⟩, ⟨.polynomial 197, [24, 11, 20, 34, 18, 47, 62], ⟨78, true, (27717/62500)⟩⟩]
def state62 : List Endpoint := [⟨78, true, (27717/62500)⟩, ⟨47, false, (348971/1000000)⟩, ⟨49, true, (252669/500000)⟩, ⟨178, true, (265839/1000000)⟩, ⟨89, false, (395229/500000)⟩, ⟨24, true, (442567/1000000)⟩, ⟨18, false, (21821/40000)⟩, ⟨89, true, (161739/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 198, [19, 31, 65, 35, 2, 12, 63], ⟨89, true, (132543/200000)⟩⟩, ⟨.polynomial 199, [65, 32, 66, 74, 61, 13, 64], ⟨689, true, (408907/1000000)⟩⟩, ⟨.polynomial 105, [38, 82, 80, 28, 4, 75, 61], ⟨14, true, (73191/200000)⟩⟩, ⟨.polynomial 200, [28, 64, 24, 83, 22, 50, 60], ⟨346, true, (208719/1000000)⟩⟩, ⟨.polynomial 106, [53, 65, 7, 84, 4, 77, 59], ⟨18, true, (459797/1000000)⟩⟩, ⟨.polynomial 106, [54, 66, 8, 85, 5, 78, 11], ⟨367, true, (163059/1000000)⟩⟩, ⟨.polynomial 201, [64, 86, 30, 79, 84, 0, 65], ⟨17, true, (18067/100000)⟩⟩, ⟨.polynomial 202, [36, 87, 6, 80, 85, 68, 13], ⟨369, true, (95361/500000)⟩⟩]
def state63 : List Endpoint := [⟨369, true, (95361/500000)⟩, ⟨17, true, (18067/100000)⟩, ⟨367, true, (163059/1000000)⟩, ⟨18, true, (459797/1000000)⟩, ⟨346, true, (208719/1000000)⟩, ⟨14, true, (73191/200000)⟩, ⟨689, true, (408907/1000000)⟩, ⟨89, true, (132543/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨369, true, (95361/500000)⟩, ⟨17, true, (18067/100000)⟩, ⟨18, true, (459797/1000000)⟩, ⟨346, true, (208719/1000000)⟩, ⟨14, true, (73191/200000)⟩, ⟨689, true, (408907/1000000)⟩, ⟨47, false, (348971/1000000)⟩, ⟨178, true, (265839/1000000)⟩, ⟨89, false, (395229/500000)⟩, ⟨467, true, (4188/15625)⟩, ⟨349, true, (30413/50000)⟩, ⟨389, true, (182937/500000)⟩, ⟨378, true, (232169/1000000)⟩, ⟨69, true, (4489/12500)⟩, ⟨48, true, (329119/1000000)⟩, ⟨478, true, (31441/125000)⟩, ⟨347, true, (168529/500000)⟩, ⟨379, true, (177631/1000000)⟩, ⟨46, true, (14803/62500)⟩, ⟨16, true, (243011/1000000)⟩, ⟨139, true, (39229/125000)⟩, ⟨148, true, (74371/200000)⟩, ⟨13, true, (80137/200000)⟩, ⟨149, true, (31093/100000)⟩, ⟨38, true, (314259/1000000)⟩, ⟨37, true, (246473/500000)⟩, ⟨37, false, (70241/125000)⟩, ⟨167, true, (23803/100000)⟩, ⟨689, false, (458711/1000000)⟩, ⟨168, false, (360443/1000000)⟩, ⟨469, false, (73011/125000)⟩, ⟨146, false, (96849/200000)⟩, ⟨367, false, (193461/1000000)⟩, ⟨137, false, (420353/1000000)⟩, ⟨78, false, (50257/100000)⟩, ⟨179, true, (12493/100000)⟩, ⟨368, true, (128259/1000000)⟩, ⟨134, false, (671629/1000000)⟩, ⟨468, true, (181519/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 3, 4, 5, 6, 9, 11, 12, 16, 17, 21, 22, 23, 27, 29, 30, 31, 35, 36, 39, 41, 43, 44, 49, 51, 52, 54, 58, 59, 60, 61, 63, 64, 65, 66, 69, 71, 72, 77, 78, 79, 81, 82, 86] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 203, [15, 0, 39, 3, 40, 36, 32], ⟨489, true, (409957/1000000)⟩⟩, ⟨.polynomial 159, [5, 18, 24, 26, 45, 17, 34], ⟨49, true, (593841/1000000)⟩⟩, ⟨.polynomial 204, [10, 35, 4, 19, 46, 14, 27], ⟨189, false, (232283/500000)⟩⟩, ⟨.polynomial 205, [7, 3, 22, 13, 21, 23, 34], ⟨39, true, (150719/250000)⟩⟩, ⟨.polynomial 110, [28, 27, 15, 8, 0, 25, 41], ⟨89, true, (678631/1000000)⟩⟩, ⟨.polynomial 206, [6, 43, 12, 23, 7, 14, 36], ⟨78, true, (452247/1000000)⟩⟩, ⟨.polynomial 206, [7, 44, 13, 24, 8, 15, 40], ⟨146, true, (435757/1000000)⟩⟩, ⟨.polynomial 160, [26, 47, 20, 48, 51, 16, 13], ⟨169, true, (28987/125000)⟩⟩]
def state64 : List Endpoint := [⟨169, true, (28987/125000)⟩, ⟨146, true, (435757/1000000)⟩, ⟨78, true, (452247/1000000)⟩, ⟨89, true, (678631/1000000)⟩, ⟨39, true, (150719/250000)⟩, ⟨189, false, (232283/500000)⟩, ⟨49, true, (593841/1000000)⟩, ⟨489, true, (409957/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 207, [10, 48, 3, 49, 52, 23, 5], ⟨47, true, (1113/4000)⟩⟩, ⟨.polynomial 208, [52, 28, 23, 51, 33, 2, 38], ⟨34, true, (527541/1000000)⟩⟩, ⟨.polynomial 209, [0, 2, 20, 29, 8, 52, 41], ⟨39, true, (671923/1000000)⟩⟩, ⟨.polynomial 210, [23, 30, 5, 53, 35, 38, 37], ⟨168, true, (308369/1000000)⟩⟩, ⟨.polynomial 211, [46, 43, 3, 0, 27, 31, 26], ⟨167, false, (293023/1000000)⟩⟩, ⟨.polynomial 162, [21, 44, 27, 5, 11, 1, 32], ⟨489, false, (126879/250000)⟩⟩, ⟨.polynomial 162, [28, 6, 13, 33, 12, 2, 22], ⟨146, true, (113563/250000)⟩⟩, ⟨.polynomial 212, [30, 7, 54, 0, 55, 3, 2], ⟨489, true, (220549/500000)⟩⟩]
def state65 : List Endpoint := [⟨489, true, (220549/500000)⟩, ⟨146, true, (113563/250000)⟩, ⟨489, false, (126879/250000)⟩, ⟨167, false, (293023/1000000)⟩, ⟨168, true, (308369/1000000)⟩, ⟨39, true, (671923/1000000)⟩, ⟨34, true, (527541/1000000)⟩, ⟨47, true, (1113/4000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨489, true, (220549/500000)⟩, ⟨146, true, (113563/250000)⟩, ⟨489, false, (126879/250000)⟩, ⟨168, true, (308369/1000000)⟩, ⟨39, true, (671923/1000000)⟩, ⟨169, true, (28987/125000)⟩, ⟨369, true, (95361/500000)⟩, ⟨17, true, (18067/100000)⟩, ⟨14, true, (73191/200000)⟩, ⟨689, true, (408907/1000000)⟩, ⟨89, false, (395229/500000)⟩, ⟨389, true, (182937/500000)⟩, ⟨378, true, (232169/1000000)⟩, ⟨69, true, (4489/12500)⟩, ⟨48, true, (329119/1000000)⟩, ⟨478, true, (31441/125000)⟩, ⟨13, true, (80137/200000)⟩, ⟨38, true, (314259/1000000)⟩, ⟨689, false, (458711/1000000)⟩, ⟨469, false, (73011/125000)⟩, ⟨137, false, (420353/1000000)⟩, ⟨78, false, (50257/100000)⟩, ⟨179, true, (12493/100000)⟩, ⟨134, false, (671629/1000000)⟩, ⟨468, true, (181519/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 4, 5, 8, 16, 17, 20, 21, 24, 27, 28, 29, 30, 31, 38, 40, 44, 46, 49, 50, 51, 53, 54, 55, 56, 57, 59] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 212, [15, 5, 25, 1, 26, 3, 2], ⟨167, true, (10187/40000)⟩⟩, ⟨.polynomial 213, [11, 21, 18, 23, 12, 8, 5], ⟨178, false, (337701/1000000)⟩⟩, ⟨.polynomial 214, [26, 24, 11, 29, 2, 1, 0], ⟨469, true, (128103/250000)⟩⟩, ⟨.polynomial 214, [27, 25, 12, 30, 3, 2, 22], ⟨178, true, (14813/50000)⟩⟩, ⟨.polynomial 163, [32, 17, 18, 10, 21, 1, 22], ⟨34, true, (280349/500000)⟩⟩, ⟨.polynomial 164, [28, 26, 13, 17, 21, 20, 1], ⟨34, false, (512367/1000000)⟩⟩]
def state66 : List Endpoint := [⟨34, false, (512367/1000000)⟩, ⟨34, true, (280349/500000)⟩, ⟨178, true, (14813/50000)⟩, ⟨469, true, (128103/250000)⟩, ⟨178, false, (337701/1000000)⟩, ⟨167, true, (10187/40000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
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
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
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
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  exact false_of_endpoints (index := areaIndex (0,3,4))
    (l := 1) (u := 0) (low := (280349/500000)) (high := (512367/1000000))
    hstate66 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmmmpppmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS hQRS
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmpppmpmm
