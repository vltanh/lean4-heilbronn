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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmmpppmp

/-! The scalar contradiction of the BC/FS route BoundsRmmmpppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmmpppmpm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmmpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-134444805441/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((35641820931/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((181229310607/5500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((55756293263/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1301010213/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((89396288441/2750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-251003757/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-15234269343/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((66286503527/1375000000000))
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

def seeds : List Endpoint := [⟨149, false, (65928576287/125000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (187711/250000)⟩, ⟨358, false, (729710163/1375000000)⟩, ⟨135, false, (174893/200000)⟩, ⟨349, false, (41268555833/50000000000)⟩, ⟨345, false, (1405471581/2500000000)⟩, ⟨289, false, (876379/1000000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨249, false, (876379/1000000)⟩, ⟨124, false, (875939945857/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187711/250000)⟩, ⟨123, false, (41115654307/62500000000)⟩, ⟨235, false, (187711/250000)⟩, ⟨49, false, (838984931359/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨38, false, (1246618733407/2200000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨28, false, (1490559433553/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (19394429397/200000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (341901599/781250000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨345, true, (25107/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (14171117513/50000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (56632919169/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmmpppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (65928576287/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((65928576287/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (28107926339/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((28107926339/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (187711/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((187711/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (729710163/1375000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((729710163/1375000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (174893/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((174893/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (41268555833/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((41268555833/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (1405471581/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((1405471581/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (876379/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((876379/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (207906860449/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((207906860449/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (876379/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((876379/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (875939945857/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((875939945857/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (187711/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((187711/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41115654307/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41115654307/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (187711/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((187711/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (838984931359/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((838984931359/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (208518379699/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((208518379699/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (1246618733407/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((1246618733407/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (16446413041/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((16446413041/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (174893/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((174893/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (1490559433553/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((1490559433553/2750000000000))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (19394429397/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-19394429397/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (341901599/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-341901599/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (21892073661/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-21892073661/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (25107/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-25107/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (14171117513/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-14171117513/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (29667162919/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-29667162919/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (56632919169/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-56632919169/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(1,[35, 16]), (-1,[13, 56]), (-1,[36, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.supportPent (0,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [58, 53, 38], ⟨245, true, (70743/250000)⟩⟩, ⟨.polynomial 1, [11, 59, 48], ⟨469, false, (690379/1000000)⟩⟩, ⟨.polynomial 2, [74, 65, 73, 66, 20], ⟨15, true, (10849/100000)⟩⟩, ⟨.polynomial 3, [80, 53, 78, 58, 14], ⟨29, true, (20661/200000)⟩⟩, ⟨.polynomial 4, [63, 57, 62, 58, 16], ⟨126, true, (51089/500000)⟩⟩, ⟨.polynomial 5, [63, 56, 60, 58, 17], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [79, 47, 76, 51, 26], ⟨346, true, (101927/1000000)⟩⟩, ⟨.polynomial 7, [79, 48, 77, 49, 27], ⟨356, true, (159977/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (159977/1000000)⟩, ⟨346, true, (101927/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (51089/500000)⟩, ⟨29, true, (20661/200000)⟩, ⟨15, true, (10849/100000)⟩, ⟨469, false, (690379/1000000)⟩, ⟨245, true, (70743/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 43, 63, 44, 20], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 9, [54, 45, 53, 48, 16], ⟨148, true, (118583/1000000)⟩⟩, ⟨.polynomial 10, [55, 41, 53, 44, 10], ⟨347, true, (63199/500000)⟩⟩, ⟨.polynomial 11, [82, 44, 74, 56, 13], ⟨14, true, (85913/500000)⟩⟩, ⟨.polynomial 12, [81, 48, 77, 56, 16], ⟨48, true, (12223/125000)⟩⟩, ⟨.polynomial 13, [9, 46, 76, 68, 29], ⟨129, true, (55641/500000)⟩⟩, ⟨.polynomial 14, [69, 39, 8, 45, 12], ⟨279, true, (111153/1000000)⟩⟩, ⟨.polynomial 15, [74, 81, 49, 91, 72, 12, 32], ⟨127, true, (145449/1000000)⟩⟩]
def state1 : List Endpoint := [⟨127, true, (145449/1000000)⟩, ⟨279, true, (111153/1000000)⟩, ⟨129, true, (55641/500000)⟩, ⟨48, true, (12223/125000)⟩, ⟨14, true, (85913/500000)⟩, ⟨347, true, (63199/500000)⟩, ⟨148, true, (118583/1000000)⟩, ⟨489, true, (106073/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 83, 57, 84, 9, 13, 37], ⟨146, true, (182011/1000000)⟩⟩, ⟨.polynomial 17, [62, 83, 51, 89, 6, 14, 34], ⟨137, true, (86213/500000)⟩⟩, ⟨.polynomial 18, [89, 71, 59, 94, 88, 72, 33], ⟨16, true, (104219/1000000)⟩⟩, ⟨.polynomial 19, [51, 15, 81, 74, 6, 13, 27], ⟨46, true, (99241/1000000)⟩⟩, ⟨.polynomial 20, [19, 61, 73, 65, 78, 62, 34], ⟨456, true, (163769/1000000)⟩⟩, ⟨.polynomial 21, [79, 3, 70, 66, 78, 62, 35], ⟨467, true, (25143/200000)⟩⟩, ⟨.polynomial 22, [55, 83, 8, 15, 77, 63, 33], ⟨369, true, (58127/500000)⟩⟩, ⟨.polynomial 23, [99, 57, 75, 11, 89, 82, 24], ⟨27, true, (153109/1000000)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (153109/1000000)⟩, ⟨369, true, (58127/500000)⟩, ⟨467, true, (25143/200000)⟩, ⟨456, true, (163769/1000000)⟩, ⟨46, true, (99241/1000000)⟩, ⟨16, true, (104219/1000000)⟩, ⟨137, true, (86213/500000)⟩, ⟨146, true, (182011/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [91, 58, 52, 12, 90, 7, 25], ⟨67, true, (26173/250000)⟩⟩, ⟨.polynomial 25, [97, 59, 22, 14, 96, 62, 30], ⟨47, true, (2979/25000)⟩⟩, ⟨.polynomial 26, [85, 51, 59, 75, 12, 4, 36], ⟨167, true, (47971/500000)⟩⟩, ⟨.polynomial 27, [101, 7, 85], ⟨24, true, (285241/1000000)⟩⟩, ⟨.polynomial 28, [4, 94, 80], ⟨25, true, (339109/1000000)⟩⟩, ⟨.polynomial 29, [99, 9, 22], ⟨34, true, (36771/125000)⟩⟩, ⟨.polynomial 30, [51, 100, 22], ⟨56, false, (38843/62500)⟩⟩, ⟨.polynomial 31, [101, 12, 72], ⟨13, true, (290219/1000000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (290219/1000000)⟩, ⟨56, false, (38843/62500)⟩, ⟨34, true, (36771/125000)⟩, ⟨25, true, (339109/1000000)⟩, ⟨24, true, (285241/1000000)⟩, ⟨167, true, (47971/500000)⟩, ⟨47, true, (2979/25000)⟩, ⟨67, true, (26173/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [98, 7, 60], ⟨56, true, (72673/250000)⟩⟩, ⟨.polynomial 33, [94, 86, 25], ⟨235, true, (345977/1000000)⟩⟩, ⟨.polynomial 34, [95, 29, 75], ⟨123, true, (144089/500000)⟩⟩, ⟨.polynomial 35, [93, 88, 14], ⟨245, true, (349769/1000000)⟩⟩, ⟨.polynomial 36, [94, 85, 14], ⟨247, true, (62343/200000)⟩⟩, ⟨.polynomial 37, [89, 22, 63], ⟨259, true, (297153/1000000)⟩⟩, ⟨.polynomial 38, [68, 66, 11], ⟨156, true, (140971/500000)⟩⟩, ⟨.polynomial 39, [66, 8], ⟨59, true, (109503/1000000)⟩⟩]
def state4 : List Endpoint := [⟨59, true, (109503/1000000)⟩, ⟨156, true, (140971/500000)⟩, ⟨259, true, (297153/1000000)⟩, ⟨247, true, (62343/200000)⟩, ⟨245, true, (349769/1000000)⟩, ⟨123, true, (144089/500000)⟩, ⟨235, true, (345977/1000000)⟩, ⟨56, true, (72673/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨59, true, (109503/1000000)⟩, ⟨156, true, (140971/500000)⟩, ⟨259, true, (297153/1000000)⟩, ⟨247, true, (62343/200000)⟩, ⟨245, true, (349769/1000000)⟩, ⟨123, true, (144089/500000)⟩, ⟨235, true, (345977/1000000)⟩, ⟨56, true, (72673/250000)⟩, ⟨13, true, (290219/1000000)⟩, ⟨34, true, (36771/125000)⟩, ⟨25, true, (339109/1000000)⟩, ⟨24, true, (285241/1000000)⟩, ⟨47, true, (2979/25000)⟩, ⟨27, true, (153109/1000000)⟩, ⟨369, true, (58127/500000)⟩, ⟨46, true, (99241/1000000)⟩, ⟨137, true, (86213/500000)⟩, ⟨127, true, (145449/1000000)⟩, ⟨279, true, (111153/1000000)⟩, ⟨129, true, (55641/500000)⟩, ⟨48, true, (12223/125000)⟩, ⟨148, true, (118583/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (159977/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (51089/500000)⟩, ⟨15, true, (10849/100000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (187711/250000)⟩, ⟨358, false, (729710163/1375000000)⟩, ⟨135, false, (174893/200000)⟩, ⟨349, false, (41268555833/50000000000)⟩, ⟨289, false, (876379/1000000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨249, false, (876379/1000000)⟩, ⟨124, false, (875939945857/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187711/250000)⟩, ⟨123, false, (41115654307/62500000000)⟩, ⟨49, false, (838984931359/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨38, false, (1246618733407/2200000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨28, false, (1490559433553/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (341901599/781250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨345, true, (25107/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 17, 20, 22, 24, 25, 26, 27, 30, 31, 32, 34, 35, 37, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82, 84, 85, 86, 88, 89, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 106, 109, 110, 112, 114, 115, 118] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [6, 37], ⟨234, true, (5631/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [49, 73, 16, 83, 48, 42], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [50, 74, 17, 84, 81, 76, 65], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [50, 71, 81, 16, 51, 40], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [51, 72, 82, 17, 85, 10], ⟨357, true, (14017/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [52, 73, 83, 18, 25, 76, 62], ⟨478, true, (23411/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [52, 72, 82, 88, 18, 9, 0], ⟨467, true, (67719/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [52, 30, 14, 87, 15, 33], ⟨16, true, (108013/1000000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (108013/1000000)⟩, ⟨467, true, (67719/500000)⟩, ⟨478, true, (23411/250000)⟩, ⟨357, true, (14017/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨234, true, (5631/50000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [52, 69, 0, 88, 17, 72], ⟨346, true, (51741/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [53, 70, 1, 89, 29, 72, 30], ⟨468, true, (24323/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [51, 68, 88, 22, 87, 64, 61], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [50, 72, 36, 86, 15, 76, 70], ⟨456, true, (17893/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [51, 73, 37, 87, 30, 72, 1], ⟨679, true, (9911/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [51, 27, 37, 88, 96, 21, 90], ⟨16, true, (63723/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [51, 2, 83, 86, 84, 16], ⟨269, true, (13359/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [52, 3, 84, 87, 50, 71], ⟨469, false, (627603/1000000)⟩⟩]
def state6 : List Endpoint := [⟨469, false, (627603/1000000)⟩, ⟨269, true, (13359/100000)⟩, ⟨16, true, (63723/500000)⟩, ⟨679, true, (9911/100000)⟩, ⟨456, true, (17893/100000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨468, true, (24323/250000)⟩, ⟨346, true, (51741/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [53, 4, 85, 88, 50, 43], ⟨156, false, (683219/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [13, 10, 84, 89, 36, 71, 6], ⟨169, true, (69233/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [52, 70, 35, 86, 17, 83, 82], ⟨347, true, (151247/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [51, 72, 79, 0, 24, 92, 38], ⟨127, true, (172159/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [51, 72, 36, 15, 83, 77, 41], ⟨478, true, (971/10000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [50, 70, 81, 16, 82, 22, 3], ⟨167, true, (12489/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [49, 74, 77, 80, 33, 32, 105], ⟨27, true, (165517/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [50, 75, 78, 81, 38, 30, 9], ⟨67, true, (135579/1000000)⟩⟩]
def state7 : List Endpoint := [⟨67, true, (135579/1000000)⟩, ⟨27, true, (165517/1000000)⟩, ⟨167, true, (12489/100000)⟩, ⟨478, true, (971/10000)⟩, ⟨127, true, (172159/1000000)⟩, ⟨347, true, (151247/1000000)⟩, ⟨169, true, (69233/500000)⟩, ⟨156, false, (683219/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [51, 76, 79, 82, 15, 47, 85], ⟨367, true, (52907/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [9, 12, 78, 18, 95, 10], ⟨279, true, (129391/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [9, 4, 76, 78, 91, 90, 17], ⟨347, true, (76513/500000)⟩⟩, ⟨.polynomial 41, [108, 68], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 42, [109, 71], ⟨58, true, (389271/1000000)⟩⟩, ⟨.polynomial 43, [4, 79], ⟨35, true, (11026/15625)⟩⟩, ⟨.polynomial 44, [97, 17], ⟨249, true, (8737/12500)⟩⟩, ⟨.polynomial 45, [8, 109, 99], ⟨25, true, (351517/1000000)⟩⟩]
def state8 : List Endpoint := [⟨25, true, (351517/1000000)⟩, ⟨249, true, (8737/12500)⟩, ⟨35, true, (11026/15625)⟩, ⟨58, true, (389271/1000000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨347, true, (76513/500000)⟩, ⟨279, true, (129391/1000000)⟩, ⟨367, true, (52907/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨25, true, (351517/1000000)⟩, ⟨249, true, (8737/12500)⟩, ⟨35, true, (11026/15625)⟩, ⟨58, true, (389271/1000000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨347, true, (76513/500000)⟩, ⟨279, true, (129391/1000000)⟩, ⟨367, true, (52907/500000)⟩, ⟨67, true, (135579/1000000)⟩, ⟨167, true, (12489/100000)⟩, ⟨478, true, (971/10000)⟩, ⟨127, true, (172159/1000000)⟩, ⟨156, false, (683219/1000000)⟩, ⟨469, false, (627603/1000000)⟩, ⟨16, true, (63723/500000)⟩, ⟨679, true, (9911/100000)⟩, ⟨456, true, (17893/100000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨468, true, (24323/250000)⟩, ⟨467, true, (67719/500000)⟩, ⟨357, true, (14017/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨234, true, (5631/50000)⟩, ⟨59, true, (109503/1000000)⟩, ⟨24, true, (285241/1000000)⟩, ⟨129, true, (55641/500000)⟩, ⟨148, true, (118583/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (187711/250000)⟩, ⟨358, false, (729710163/1375000000)⟩, ⟨135, false, (174893/200000)⟩, ⟨349, false, (41268555833/50000000000)⟩, ⟨289, false, (876379/1000000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨124, false, (875939945857/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187711/250000)⟩, ⟨123, false, (41115654307/62500000000)⟩, ⟨49, false, (838984931359/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨38, false, (1246618733407/2200000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨28, false, (1490559433553/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (341901599/781250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨345, true, (25107/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 16, 18, 19, 20, 21, 22, 25, 27, 28, 29, 30, 31, 32, 43, 51, 53, 54, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109, 110, 112, 114, 115, 116] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [78, 14, 62], ⟨13, true, (156723/500000)⟩⟩, ⟨.polynomial 47, [79, 76, 23], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 48, [79, 10, 54], ⟨56, true, (321579/1000000)⟩⟩, ⟨.polynomial 49, [77, 71, 10], ⟨237, true, (145907/500000)⟩⟩, ⟨.polynomial 0, [75, 74, 20], ⟨245, true, (36493/100000)⟩⟩, ⟨.polynomial 50, [76, 73, 24], ⟨247, true, (160719/500000)⟩⟩, ⟨.polynomial 51, [75, 17, 60], ⟨125, true, (358159/1000000)⟩⟩, ⟨.polynomial 52, [76, 13, 58], ⟨259, true, (315391/1000000)⟩⟩]
def state9 : List Endpoint := [⟨259, true, (315391/1000000)⟩, ⟨125, true, (358159/1000000)⟩, ⟨247, true, (160719/500000)⟩, ⟨245, true, (36493/100000)⟩, ⟨237, true, (145907/500000)⟩, ⟨56, true, (321579/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨13, true, (156723/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [28, 69, 59], ⟨359, true, (32617/100000)⟩⟩, ⟨.polynomial 54, [65, 64, 26], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 55, [64, 62, 19], ⟨156, true, (31089/100000)⟩⟩, ⟨.polynomial 2, [13, 87, 10, 36, 55], ⟨15, true, (119833/1000000)⟩⟩, ⟨.polynomial 3, [38, 39, 92, 13, 50], ⟨29, true, (110447/1000000)⟩⟩, ⟨.polynomial 4, [85, 83, 84, 6, 52], ⟨126, true, (112251/1000000)⟩⟩, ⟨.polynomial 5, [85, 6, 15, 84, 53], ⟨269, true, (34179/250000)⟩⟩, ⟨.polynomial 6, [19, 77, 93, 80, 61], ⟨346, true, (107549/1000000)⟩⟩]
def state10 : List Endpoint := [⟨346, true, (107549/1000000)⟩, ⟨269, true, (34179/250000)⟩, ⟨126, true, (112251/1000000)⟩, ⟨29, true, (110447/1000000)⟩, ⟨15, true, (119833/1000000)⟩, ⟨156, true, (31089/100000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨359, true, (32617/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 7, [18, 78, 94, 79, 62], ⟨356, true, (80813/500000)⟩⟩, ⟨.polynomial 56, [41, 46, 18, 81, 52], ⟨248, true, (93229/1000000)⟩⟩, ⟨.polynomial 8, [0, 75, 19, 76, 57], ⟨489, true, (106773/1000000)⟩⟩, ⟨.polynomial 57, [21, 72, 7, 10, 53], ⟨59, true, (1871/15625)⟩⟩, ⟨.polynomial 11, [19, 10, 96, 85, 51], ⟨14, true, (98571/500000)⟩⟩, ⟨.polynomial 12, [19, 79, 24, 85, 54], ⟨48, true, (121501/1000000)⟩⟩, ⟨.polynomial 13, [9, 12, 98, 23, 64], ⟨129, true, (117507/1000000)⟩⟩, ⟨.polynomial 14, [24, 38, 8, 78, 36], ⟨279, true, (130637/1000000)⟩⟩]
def state11 : List Endpoint := [⟨279, true, (130637/1000000)⟩, ⟨129, true, (117507/1000000)⟩, ⟨48, true, (121501/1000000)⟩, ⟨14, true, (98571/500000)⟩, ⟨59, true, (1871/15625)⟩, ⟨489, true, (106773/1000000)⟩, ⟨248, true, (93229/1000000)⟩, ⟨356, true, (80813/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 19, [42, 11, 99, 25, 2, 9, 60], ⟨46, true, (26347/250000)⟩⟩, ⟨.polynomial 22, [15, 99, 2, 9, 26, 87, 63], ⟨369, true, (3023/25000)⟩⟩, ⟨.polynomial 58, [8, 0, 7, 100, 27, 48, 62], ⟨346, true, (2959/25000)⟩⟩, ⟨.polynomial 23, [27, 83, 96, 6, 104, 99, 57], ⟨27, true, (169293/1000000)⟩⟩, ⟨.polynomial 25, [30, 84, 16, 33, 27, 87, 62], ⟨47, true, (129353/1000000)⟩⟩, ⟨.polynomial 59, [31, 46, 17, 90, 28, 80, 63], ⟨79, true, (141357/1000000)⟩⟩, ⟨.polynomial 27, [109, 5, 101], ⟨24, true, (72847/250000)⟩⟩, ⟨.polynomial 28, [3, 108, 100], ⟨25, true, (355293/1000000)⟩⟩]
def state12 : List Endpoint := [⟨25, true, (355293/1000000)⟩, ⟨24, true, (72847/250000)⟩, ⟨79, true, (141357/1000000)⟩, ⟨47, true, (129353/1000000)⟩, ⟨27, true, (169293/1000000)⟩, ⟨346, true, (2959/25000)⟩, ⟨369, true, (3023/25000)⟩, ⟨46, true, (26347/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 33, [106, 102, 15], ⟨235, true, (173813/500000)⟩⟩, ⟨.polynomial 34, [107, 19, 95], ⟨123, true, (298251/1000000)⟩⟩, ⟨.polynomial 37, [103, 10, 85], ⟨259, true, (316637/1000000)⟩⟩, ⟨.polynomial 60, [31, 56], ⟨234, true, (121517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [86, 107, 11, 115, 34, 109, 100], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [86, 106, 114, 9, 39, 4], ⟨357, true, (28393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 105, 113, 117, 9, 32, 48], ⟨467, true, (1129/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [86, 22, 36, 117, 38, 27], ⟨16, true, (32003/250000)⟩⟩]
def state13 : List Endpoint := [⟨16, true, (32003/250000)⟩, ⟨467, true, (1129/8000)⟩, ⟨357, true, (28393/200000)⟩, ⟨368, true, (15181/125000)⟩, ⟨234, true, (121517/1000000)⟩, ⟨259, true, (316637/1000000)⟩, ⟨123, true, (298251/1000000)⟩, ⟨235, true, (173813/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨16, true, (32003/250000)⟩, ⟨467, true, (1129/8000)⟩, ⟨357, true, (28393/200000)⟩, ⟨368, true, (15181/125000)⟩, ⟨234, true, (121517/1000000)⟩, ⟨259, true, (316637/1000000)⟩, ⟨123, true, (298251/1000000)⟩, ⟨25, true, (355293/1000000)⟩, ⟨24, true, (72847/250000)⟩, ⟨79, true, (141357/1000000)⟩, ⟨47, true, (129353/1000000)⟩, ⟨346, true, (2959/25000)⟩, ⟨369, true, (3023/25000)⟩, ⟨46, true, (26347/250000)⟩, ⟨129, true, (117507/1000000)⟩, ⟨48, true, (121501/1000000)⟩, ⟨59, true, (1871/15625)⟩, ⟨489, true, (106773/1000000)⟩, ⟨356, true, (80813/500000)⟩, ⟨269, true, (34179/250000)⟩, ⟨126, true, (112251/1000000)⟩, ⟨15, true, (119833/1000000)⟩, ⟨156, true, (31089/100000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨245, true, (36493/100000)⟩, ⟨56, true, (321579/1000000)⟩, ⟨13, true, (156723/500000)⟩, ⟨249, true, (8737/12500)⟩, ⟨35, true, (11026/15625)⟩, ⟨67, true, (135579/1000000)⟩, ⟨127, true, (172159/1000000)⟩, ⟨156, false, (683219/1000000)⟩, ⟨469, false, (627603/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨148, true, (118583/1000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (187711/250000)⟩, ⟨358, false, (729710163/1375000000)⟩, ⟨135, false, (174893/200000)⟩, ⟨349, false, (41268555833/50000000000)⟩, ⟨289, false, (876379/1000000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨124, false, (875939945857/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187711/250000)⟩, ⟨123, false, (41115654307/62500000000)⟩, ⟨49, false, (838984931359/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨38, false, (1246618733407/2200000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨28, false, (1490559433553/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (341901599/781250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨345, true, (25107/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18, 20, 21, 23, 25, 26, 28, 29, 30, 35, 37, 39, 41, 42, 48, 51, 52, 53, 57, 61, 63, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [53, 69, 0, 85, 15, 71, 36], ⟨468, true, (20129/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [54, 70, 1, 86, 10, 69, 34], ⟨679, true, (5169/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [52, 68, 86, 12, 85, 25, 62], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [38, 62, 32, 87, 18, 68, 2], ⟨478, true, (9863/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [52, 73, 24, 85, 28, 77, 71], ⟨456, true, (181073/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [52, 17, 24, 86, 92, 31, 88], ⟨16, true, (133139/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [52, 1, 83, 84, 33, 11], ⟨269, true, (34221/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [41, 8, 82, 85, 21, 30, 4], ⟨169, true, (147183/1000000)⟩⟩]
def state14 : List Endpoint := [⟨169, true, (147183/1000000)⟩, ⟨269, true, (34221/250000)⟩, ⟨16, true, (133139/1000000)⟩, ⟨456, true, (181073/1000000)⟩, ⟨478, true, (9863/100000)⟩, ⟨179, true, (15181/125000)⟩, ⟨679, true, (5169/50000)⟩, ⟨468, true, (20129/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [52, 69, 38, 84, 12, 81, 80], ⟨347, true, (157723/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [51, 71, 77, 0, 15, 88, 23], ⟨127, true, (178117/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [49, 68, 78, 12, 79, 32, 2], ⟨167, true, (16279/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [48, 72, 74, 77, 24, 36, 5], ⟨67, true, (9109/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [49, 73, 75, 78, 23, 30, 81], ⟨367, true, (27137/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [45, 11, 75, 14, 40, 6], ⟨279, true, (135417/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [45, 3, 73, 75, 87, 86, 25], ⟨347, true, (32643/200000)⟩⟩, ⟨.polynomial 42, [43, 67], ⟨58, true, (395813/1000000)⟩⟩]
def state15 : List Endpoint := [⟨58, true, (395813/1000000)⟩, ⟨347, true, (32643/200000)⟩, ⟨279, true, (135417/1000000)⟩, ⟨367, true, (27137/250000)⟩, ⟨67, true, (9109/62500)⟩, ⟨167, true, (16279/125000)⟩, ⟨127, true, (178117/1000000)⟩, ⟨347, true, (157723/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 43, [3, 75], ⟨35, true, (354199/500000)⟩⟩, ⟨.polynomial 44, [92, 15], ⟨249, true, (70323/100000)⟩⟩, ⟨.polynomial 46, [103, 12, 87], ⟨13, true, (319139/1000000)⟩⟩, ⟨.polynomial 47, [104, 101, 22], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 48, [104, 8, 79], ⟨56, true, (10367/31250)⟩⟩, ⟨.polynomial 49, [102, 96, 8], ⟨237, true, (73637/250000)⟩⟩, ⟨.polynomial 0, [100, 99, 17], ⟨245, true, (367073/1000000)⟩⟩, ⟨.polynomial 50, [101, 98, 24], ⟨247, true, (2617/8000)⟩⟩]
def state16 : List Endpoint := [⟨247, true, (2617/8000)⟩, ⟨245, true, (367073/1000000)⟩, ⟨237, true, (73637/250000)⟩, ⟨56, true, (10367/31250)⟩, ⟨38, true, (38431/125000)⟩, ⟨13, true, (319139/1000000)⟩, ⟨249, true, (70323/100000)⟩, ⟨35, true, (354199/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [100, 14, 85], ⟨125, true, (364117/1000000)⟩⟩, ⟨.polynomial 52, [101, 11, 83], ⟨259, true, (321417/1000000)⟩⟩, ⟨.polynomial 53, [28, 94, 84], ⟨359, true, (65593/200000)⟩⟩, ⟨.polynomial 54, [90, 89, 24], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 55, [89, 87, 17], ⟨156, true, (39529/125000)⟩⟩, ⟨.polynomial 61, [10, 8, 114, 50, 83], ⟨16, true, (26763/200000)⟩⟩, ⟨.polynomial 2, [13, 113, 11, 46, 81], ⟨15, true, (31201/250000)⟩⟩, ⟨.polynomial 3, [39, 45, 118, 13, 76], ⟨29, true, (14219/125000)⟩⟩]
def state17 : List Endpoint := [⟨29, true, (14219/125000)⟩, ⟨15, true, (31201/250000)⟩, ⟨16, true, (26763/200000)⟩, ⟨156, true, (39529/125000)⟩, ⟨149, true, (38431/125000)⟩, ⟨359, true, (65593/200000)⟩, ⟨259, true, (321417/1000000)⟩, ⟨125, true, (364117/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨29, true, (14219/125000)⟩, ⟨15, true, (31201/250000)⟩, ⟨16, true, (26763/200000)⟩, ⟨156, true, (39529/125000)⟩, ⟨149, true, (38431/125000)⟩, ⟨359, true, (65593/200000)⟩, ⟨259, true, (321417/1000000)⟩, ⟨125, true, (364117/1000000)⟩, ⟨247, true, (2617/8000)⟩, ⟨245, true, (367073/1000000)⟩, ⟨237, true, (73637/250000)⟩, ⟨56, true, (10367/31250)⟩, ⟨38, true, (38431/125000)⟩, ⟨13, true, (319139/1000000)⟩, ⟨249, true, (70323/100000)⟩, ⟨35, true, (354199/500000)⟩, ⟨58, true, (395813/1000000)⟩, ⟨347, true, (32643/200000)⟩, ⟨67, true, (9109/62500)⟩, ⟨478, true, (9863/100000)⟩, ⟨179, true, (15181/125000)⟩, ⟨679, true, (5169/50000)⟩, ⟨368, true, (15181/125000)⟩, ⟨234, true, (121517/1000000)⟩, ⟨25, true, (355293/1000000)⟩, ⟨346, true, (2959/25000)⟩, ⟨489, true, (106773/1000000)⟩, ⟨156, false, (683219/1000000)⟩, ⟨469, false, (627603/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨148, true, (118583/1000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (187711/250000)⟩, ⟨358, false, (729710163/1375000000)⟩, ⟨135, false, (174893/200000)⟩, ⟨349, false, (41268555833/50000000000)⟩, ⟨289, false, (876379/1000000)⟩, ⟨124, false, (875939945857/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187711/250000)⟩, ⟨123, false, (41115654307/62500000000)⟩, ⟨49, false, (838984931359/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨38, false, (1246618733407/2200000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨28, false, (1490559433553/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (341901599/781250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨345, true, (25107/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 28, 29, 30, 35, 36, 39, 43, 49, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 4, [73, 71, 72, 7, 40], ⟨126, true, (56527/500000)⟩⟩, ⟨.polynomial 5, [73, 7, 15, 72, 41], ⟨269, true, (17263/125000)⟩⟩, ⟨.polynomial 7, [17, 65, 81, 66, 49], ⟨356, true, (40503/250000)⟩⟩, ⟨.polynomial 56, [26, 29, 17, 68, 40], ⟨248, true, (94957/1000000)⟩⟩, ⟨.polynomial 8, [0, 62, 18, 63, 44], ⟨489, true, (107581/1000000)⟩⟩, ⟨.polynomial 57, [20, 59, 6, 10, 41], ⟨59, true, (24429/200000)⟩⟩, ⟨.polynomial 11, [19, 10, 83, 72, 39], ⟨14, true, (100607/500000)⟩⟩, ⟨.polynomial 12, [19, 66, 23, 72, 42], ⟨48, true, (3081/25000)⟩⟩]
def state18 : List Endpoint := [⟨48, true, (3081/25000)⟩, ⟨14, true, (100607/500000)⟩, ⟨59, true, (24429/200000)⟩, ⟨489, true, (107581/1000000)⟩, ⟨248, true, (94957/1000000)⟩, ⟨356, true, (40503/250000)⟩, ⟨269, true, (17263/125000)⟩, ⟨126, true, (56527/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 13, [8, 12, 85, 22, 51], ⟨129, true, (29909/250000)⟩⟩, ⟨.polynomial 14, [23, 30, 7, 65, 37], ⟨279, true, (68151/500000)⟩⟩, ⟨.polynomial 22, [14, 85, 1, 35, 24, 73, 49], ⟨369, true, (12347/100000)⟩⟩, ⟨.polynomial 58, [7, 0, 6, 86, 25, 33, 49], ⟨346, true, (122247/1000000)⟩⟩, ⟨.polynomial 23, [36, 69, 82, 5, 90, 85, 44], ⟨27, true, (5331/31250)⟩⟩, ⟨.polynomial 25, [28, 70, 14, 30, 26, 73, 49], ⟨47, true, (132573/1000000)⟩⟩, ⟨.polynomial 59, [29, 34, 15, 76, 27, 66, 50], ⟨79, true, (145597/1000000)⟩⟩, ⟨.polynomial 28, [2, 93, 85], ⟨25, true, (22287/62500)⟩⟩]
def state19 : List Endpoint := [⟨25, true, (22287/62500)⟩, ⟨79, true, (145597/1000000)⟩, ⟨47, true, (132573/1000000)⟩, ⟨27, true, (5331/31250)⟩, ⟨346, true, (122247/1000000)⟩, ⟨369, true, (12347/100000)⟩, ⟨279, true, (68151/500000)⟩, ⟨129, true, (29909/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 31, [95, 18, 79], ⟨13, true, (63963/200000)⟩⟩, ⟨.polynomial 33, [92, 88, 14], ⟨235, true, (87003/250000)⟩⟩, ⟨.polynomial 34, [93, 17, 81], ⟨123, true, (149527/500000)⟩⟩, ⟨.polynomial 37, [89, 9, 71], ⟨259, true, (161151/500000)⟩⟩, ⟨.polynomial 62, [31, 64], ⟨46, true, (107987/1000000)⟩⟩, ⟨.polynomial 60, [31, 50], ⟨234, true, (3833/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [73, 94, 1, 102, 34, 96, 87], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [73, 93, 101, 10, 38, 5], ⟨357, true, (28477/200000)⟩⟩]
def state20 : List Endpoint := [⟨357, true, (28477/200000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨234, true, (3833/31250)⟩, ⟨46, true, (107987/1000000)⟩, ⟨259, true, (161151/500000)⟩, ⟨123, true, (149527/500000)⟩, ⟨235, true, (87003/250000)⟩, ⟨13, true, (63963/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 92, 100, 104, 10, 32, 43], ⟨467, true, (143659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [73, 22, 36, 104, 8, 26], ⟨16, true, (673/5000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [73, 89, 0, 105, 18, 91, 57], ⟨468, true, (100891/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [74, 90, 1, 106, 12, 89, 47], ⟨679, true, (104457/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [72, 88, 106, 14, 105, 32, 82], ⟨179, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [59, 82, 47, 107, 21, 88, 2], ⟨478, true, (4947/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [72, 93, 29, 105, 39, 97, 91], ⟨456, true, (2834/15625)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [72, 20, 29, 106, 112, 14, 108], ⟨16, true, (67359/500000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (67359/500000)⟩, ⟨456, true, (2834/15625)⟩, ⟨478, true, (4947/50000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨679, true, (104457/1000000)⟩, ⟨468, true, (100891/1000000)⟩, ⟨16, true, (673/5000)⟩, ⟨467, true, (143659/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨16, true, (67359/500000)⟩, ⟨456, true, (2834/15625)⟩, ⟨478, true, (4947/50000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨679, true, (104457/1000000)⟩, ⟨467, true, (143659/1000000)⟩, ⟨357, true, (28477/200000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨234, true, (3833/31250)⟩, ⟨46, true, (107987/1000000)⟩, ⟨259, true, (161151/500000)⟩, ⟨123, true, (149527/500000)⟩, ⟨25, true, (22287/62500)⟩, ⟨346, true, (122247/1000000)⟩, ⟨129, true, (29909/250000)⟩, ⟨59, true, (24429/200000)⟩, ⟨489, true, (107581/1000000)⟩, ⟨356, true, (40503/250000)⟩, ⟨15, true, (31201/250000)⟩, ⟨156, true, (39529/125000)⟩, ⟨149, true, (38431/125000)⟩, ⟨56, true, (10367/31250)⟩, ⟨249, true, (70323/100000)⟩, ⟨35, true, (354199/500000)⟩, ⟨347, true, (32643/200000)⟩, ⟨156, false, (683219/1000000)⟩, ⟨469, false, (627603/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨148, true, (118583/1000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (187711/250000)⟩, ⟨358, false, (729710163/1375000000)⟩, ⟨135, false, (174893/200000)⟩, ⟨349, false, (41268555833/50000000000)⟩, ⟨289, false, (876379/1000000)⟩, ⟨124, false, (875939945857/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41115654307/62500000000)⟩, ⟨49, false, (838984931359/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨38, false, (1246618733407/2200000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨28, false, (1490559433553/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (341901599/781250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨345, true, (25107/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 16, 20, 23, 26, 27, 29, 33, 35, 36, 43, 46, 47, 49, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [38, 1, 68, 69, 22, 10], ⟨269, true, (138223/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [28, 6, 67, 70, 15, 21, 4], ⟨169, true, (74623/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [37, 55, 61, 26, 13, 72, 16], ⟨127, true, (11241/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [35, 52, 62, 9, 63, 22, 1], ⟨167, true, (26263/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [34, 56, 58, 61, 13, 25, 4], ⟨67, true, (74713/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [35, 57, 59, 62, 18, 22, 65], ⟨367, true, (21851/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [32, 10, 59, 11, 28, 5], ⟨279, true, (68763/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [32, 3, 57, 59, 71, 70, 20], ⟨347, true, (165837/1000000)⟩⟩]
def state22 : List Endpoint := [⟨347, true, (165837/1000000)⟩, ⟨279, true, (68763/500000)⟩, ⟨367, true, (21851/200000)⟩, ⟨67, true, (74713/500000)⟩, ⟨167, true, (26263/200000)⟩, ⟨127, true, (11241/62500)⟩, ⟨169, true, (74623/500000)⟩, ⟨269, true, (138223/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 42, [31, 51], ⟨58, true, (198673/500000)⟩⟩, ⟨.polynomial 43, [3, 59], ⟨35, true, (141821/200000)⟩⟩, ⟨.polynomial 44, [76, 14], ⟨249, true, (704307/1000000)⟩⟩, ⟨.polynomial 63, [88, 20, 80], ⟨24, true, (293987/1000000)⟩⟩, ⟨.polynomial 46, [88, 12, 72], ⟨13, true, (160359/500000)⟩⟩, ⟨.polynomial 47, [89, 86, 20], ⟨38, true, (307903/1000000)⟩⟩, ⟨.polynomial 48, [89, 9, 64], ⟨56, true, (167713/500000)⟩⟩, ⟨.polynomial 49, [87, 81, 9], ⟨237, true, (59051/200000)⟩⟩]
def state23 : List Endpoint := [⟨237, true, (59051/200000)⟩, ⟨56, true, (167713/500000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨13, true, (160359/500000)⟩, ⟨24, true, (293987/1000000)⟩, ⟨249, true, (704307/1000000)⟩, ⟨35, true, (141821/200000)⟩, ⟨58, true, (198673/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 0, [85, 84, 17], ⟨245, true, (22961/62500)⟩⟩, ⟨.polynomial 50, [86, 83, 22], ⟨247, true, (329659/1000000)⟩⟩, ⟨.polynomial 51, [85, 15, 70], ⟨125, true, (11433/31250)⟩⟩, ⟨.polynomial 52, [86, 12, 68], ⟨259, true, (161763/500000)⟩⟩, ⟨.polynomial 53, [26, 79, 69], ⟨359, true, (65677/200000)⟩⟩, ⟨.polynomial 54, [75, 74, 24], ⟨149, true, (307903/1000000)⟩⟩, ⟨.polynomial 55, [74, 72, 18], ⟨156, true, (63463/200000)⟩⟩, ⟨.polynomial 61, [10, 8, 99, 41, 68], ⟨16, true, (136293/1000000)⟩⟩]
def state24 : List Endpoint := [⟨16, true, (136293/1000000)⟩, ⟨156, true, (63463/200000)⟩, ⟨149, true, (307903/1000000)⟩, ⟨359, true, (65677/200000)⟩, ⟨259, true, (161763/500000)⟩, ⟨125, true, (11433/31250)⟩, ⟨247, true, (329659/1000000)⟩, ⟨245, true, (22961/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 2, [14, 98, 11, 39, 66], ⟨15, true, (126033/1000000)⟩⟩, ⟨.polynomial 3, [13, 39, 103, 14, 62], ⟨29, true, (11493/100000)⟩⟩, ⟨.polynomial 4, [96, 94, 95, 7, 64], ⟨126, true, (14161/125000)⟩⟩, ⟨.polynomial 5, [96, 7, 16, 95, 65], ⟨269, true, (69267/500000)⟩⟩, ⟨.polynomial 7, [18, 88, 104, 89, 72], ⟨356, true, (2533/15625)⟩⟩, ⟨.polynomial 56, [37, 45, 18, 91, 64], ⟨248, true, (47673/500000)⟩⟩, ⟨.polynomial 8, [0, 85, 19, 86, 68], ⟨489, true, (107779/1000000)⟩⟩, ⟨.polynomial 57, [21, 82, 6, 10, 65], ⟨59, true, (61371/500000)⟩⟩]
def state25 : List Endpoint := [⟨59, true, (61371/500000)⟩, ⟨489, true, (107779/1000000)⟩, ⟨248, true, (47673/500000)⟩, ⟨356, true, (2533/15625)⟩, ⟨269, true, (69267/500000)⟩, ⟨126, true, (14161/125000)⟩, ⟨29, true, (11493/100000)⟩, ⟨15, true, (126033/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 11, [19, 10, 106, 95, 63], ⟨14, true, (202129/1000000)⟩⟩, ⟨.polynomial 12, [19, 89, 24, 95, 66], ⟨48, true, (30897/250000)⟩⟩, ⟨.polynomial 13, [8, 12, 108, 23, 74], ⟨129, true, (120249/1000000)⟩⟩, ⟨.polynomial 14, [24, 39, 7, 88, 61], ⟨279, true, (137751/1000000)⟩⟩, ⟨.polynomial 22, [14, 108, 1, 49, 25, 96, 73], ⟨369, true, (497/4000)⟩⟩, ⟨.polynomial 58, [7, 0, 6, 109, 26, 44, 73], ⟨346, true, (122923/1000000)⟩⟩, ⟨.polynomial 23, [50, 92, 105, 5, 113, 108, 68], ⟨27, true, (85479/500000)⟩⟩, ⟨.polynomial 25, [29, 93, 14, 31, 26, 96, 73], ⟨47, true, (133423/1000000)⟩⟩]
def state26 : List Endpoint := [⟨47, true, (133423/1000000)⟩, ⟨27, true, (85479/500000)⟩, ⟨346, true, (122923/1000000)⟩, ⟨369, true, (497/4000)⟩, ⟨279, true, (137751/1000000)⟩, ⟨129, true, (120249/1000000)⟩, ⟨48, true, (30897/250000)⟩, ⟨14, true, (202129/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨47, true, (133423/1000000)⟩, ⟨27, true, (85479/500000)⟩, ⟨346, true, (122923/1000000)⟩, ⟨279, true, (137751/1000000)⟩, ⟨129, true, (120249/1000000)⟩, ⟨48, true, (30897/250000)⟩, ⟨59, true, (61371/500000)⟩, ⟨489, true, (107779/1000000)⟩, ⟨356, true, (2533/15625)⟩, ⟨126, true, (14161/125000)⟩, ⟨15, true, (126033/1000000)⟩, ⟨16, true, (136293/1000000)⟩, ⟨156, true, (63463/200000)⟩, ⟨149, true, (307903/1000000)⟩, ⟨247, true, (329659/1000000)⟩, ⟨245, true, (22961/62500)⟩, ⟨237, true, (59051/200000)⟩, ⟨56, true, (167713/500000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨13, true, (160359/500000)⟩, ⟨249, true, (704307/1000000)⟩, ⟨35, true, (141821/200000)⟩, ⟨347, true, (165837/1000000)⟩, ⟨67, true, (74713/500000)⟩, ⟨478, true, (4947/50000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨156, false, (683219/1000000)⟩, ⟨469, false, (627603/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨148, true, (118583/1000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (187711/250000)⟩, ⟨358, false, (729710163/1375000000)⟩, ⟨135, false, (174893/200000)⟩, ⟨349, false, (41268555833/50000000000)⟩, ⟨289, false, (876379/1000000)⟩, ⟨124, false, (875939945857/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41115654307/62500000000)⟩, ⟨49, false, (838984931359/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨38, false, (1246618733407/2200000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨28, false, (1490559433553/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (341901599/781250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨345, true, (25107/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 4, 5, 6, 8, 9, 11, 13, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 29, 30, 32, 35, 42, 43, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 59, [21, 25, 10, 60, 19, 50, 35], ⟨79, true, (146363/1000000)⟩⟩, ⟨.polynomial 28, [2, 77, 69], ⟨25, true, (178479/500000)⟩⟩, ⟨.polynomial 31, [79, 13, 63], ⟨13, true, (322293/1000000)⟩⟩, ⟨.polynomial 33, [76, 72, 11], ⟨235, true, (21757/62500)⟩⟩, ⟨.polynomial 34, [77, 13, 65], ⟨123, true, (37411/125000)⟩⟩, ⟨.polynomial 37, [73, 8, 55], ⟨259, true, (323751/1000000)⟩⟩, ⟨.polynomial 62, [23, 48], ⟨46, true, (21837/200000)⟩⟩, ⟨.polynomial 60, [23, 35], ⟨234, true, (2459/20000)⟩⟩]
def state27 : List Endpoint := [⟨234, true, (2459/20000)⟩, ⟨46, true, (21837/200000)⟩, ⟨259, true, (323751/1000000)⟩, ⟨123, true, (37411/125000)⟩, ⟨235, true, (21757/62500)⟩, ⟨13, true, (322293/1000000)⟩, ⟨25, true, (178479/500000)⟩, ⟨79, true, (146363/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [57, 78, 1, 86, 26, 80, 71], ⟨368, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [57, 77, 85, 10, 30, 5], ⟨357, true, (71247/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [57, 76, 84, 88, 10, 24, 34], ⟨467, true, (144443/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [57, 19, 28, 88, 8, 21], ⟨16, true, (34257/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [57, 73, 0, 89, 17, 75, 42], ⟨468, true, (5047/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [58, 74, 1, 90, 12, 73, 38], ⟨679, true, (104629/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [56, 72, 90, 14, 89, 27, 66], ⟨179, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [44, 66, 38, 91, 20, 72, 2], ⟨478, true, (99001/1000000)⟩⟩]
def state28 : List Endpoint := [⟨478, true, (99001/1000000)⟩, ⟨179, true, (24393/200000)⟩, ⟨679, true, (104629/1000000)⟩, ⟨468, true, (5047/50000)⟩, ⟨16, true, (34257/250000)⟩, ⟨467, true, (144443/1000000)⟩, ⟨357, true, (71247/500000)⟩, ⟨368, true, (24393/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [56, 77, 25, 89, 31, 81, 75], ⟨456, true, (181419/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [56, 0, 86, 87, 37, 11], ⟨269, true, (34641/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [46, 7, 85, 88, 22, 31, 3], ⟨169, true, (37437/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [55, 73, 79, 41, 14, 90, 23], ⟨127, true, (180357/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [53, 70, 80, 10, 81, 32, 1], ⟨167, true, (131553/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [52, 74, 76, 79, 14, 38, 9], ⟨67, true, (151219/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [53, 75, 77, 80, 24, 30, 83], ⟨367, true, (109383/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [50, 9, 77, 12, 43, 5], ⟨279, true, (137949/1000000)⟩⟩]
def state29 : List Endpoint := [⟨279, true, (137949/1000000)⟩, ⟨367, true, (109383/1000000)⟩, ⟨67, true, (151219/1000000)⟩, ⟨167, true, (131553/1000000)⟩, ⟨127, true, (180357/1000000)⟩, ⟨169, true, (37437/250000)⟩, ⟨269, true, (34641/250000)⟩, ⟨456, true, (181419/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [50, 3, 75, 77, 89, 88, 26], ⟨347, true, (41573/250000)⟩⟩, ⟨.polynomial 42, [46, 69], ⟨58, true, (397743/1000000)⟩⟩, ⟨.polynomial 43, [3, 77], ⟨35, true, (709233/1000000)⟩⟩, ⟨.polynomial 44, [94, 13], ⟨249, true, (704479/1000000)⟩⟩, ⟨.polynomial 63, [106, 21, 98], ⟨24, true, (59037/200000)⟩⟩, ⟨.polynomial 46, [106, 17, 90], ⟨13, true, (80757/250000)⟩⟩, ⟨.polynomial 47, [107, 104, 21], ⟨38, true, (61593/200000)⟩⟩, ⟨.polynomial 48, [107, 9, 82], ⟨56, true, (337219/1000000)⟩⟩]
def state30 : List Endpoint := [⟨56, true, (337219/1000000)⟩, ⟨38, true, (61593/200000)⟩, ⟨13, true, (80757/250000)⟩, ⟨24, true, (59037/200000)⟩, ⟨249, true, (704479/1000000)⟩, ⟨35, true, (709233/1000000)⟩, ⟨58, true, (397743/1000000)⟩, ⟨347, true, (41573/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 49, [105, 99, 9], ⟨237, true, (295383/1000000)⟩⟩, ⟨.polynomial 0, [103, 102, 16], ⟨245, true, (367419/1000000)⟩⟩, ⟨.polynomial 50, [104, 101, 23], ⟨247, true, (330443/1000000)⟩⟩, ⟨.polynomial 51, [103, 15, 88], ⟨125, true, (366357/1000000)⟩⟩, ⟨.polynomial 52, [104, 12, 86], ⟨259, true, (323949/1000000)⟩⟩, ⟨.polynomial 53, [27, 97, 87], ⟨359, true, (164247/500000)⟩⟩, ⟨.polynomial 54, [93, 92, 23], ⟨149, true, (61593/200000)⟩⟩, ⟨.polynomial 55, [92, 90, 18], ⟨156, true, (317553/1000000)⟩⟩]
def state31 : List Endpoint := [⟨156, true, (317553/1000000)⟩, ⟨149, true, (61593/200000)⟩, ⟨359, true, (164247/500000)⟩, ⟨259, true, (323949/1000000)⟩, ⟨125, true, (366357/1000000)⟩, ⟨247, true, (330443/1000000)⟩, ⟨245, true, (367419/1000000)⟩, ⟨237, true, (295383/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨156, true, (317553/1000000)⟩, ⟨149, true, (61593/200000)⟩, ⟨359, true, (164247/500000)⟩, ⟨259, true, (323949/1000000)⟩, ⟨125, true, (366357/1000000)⟩, ⟨247, true, (330443/1000000)⟩, ⟨245, true, (367419/1000000)⟩, ⟨237, true, (295383/1000000)⟩, ⟨56, true, (337219/1000000)⟩, ⟨38, true, (61593/200000)⟩, ⟨13, true, (80757/250000)⟩, ⟨24, true, (59037/200000)⟩, ⟨249, true, (704479/1000000)⟩, ⟨35, true, (709233/1000000)⟩, ⟨58, true, (397743/1000000)⟩, ⟨347, true, (41573/250000)⟩, ⟨67, true, (151219/1000000)⟩, ⟨478, true, (99001/1000000)⟩, ⟨179, true, (24393/200000)⟩, ⟨679, true, (104629/1000000)⟩, ⟨368, true, (24393/200000)⟩, ⟨234, true, (2459/20000)⟩, ⟨25, true, (178479/500000)⟩, ⟨346, true, (122923/1000000)⟩, ⟨129, true, (120249/1000000)⟩, ⟨59, true, (61371/500000)⟩, ⟨489, true, (107779/1000000)⟩, ⟨15, true, (126033/1000000)⟩, ⟨156, false, (683219/1000000)⟩, ⟨469, false, (627603/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨148, true, (118583/1000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (187711/250000)⟩, ⟨358, false, (729710163/1375000000)⟩, ⟨135, false, (174893/200000)⟩, ⟨349, false, (41268555833/50000000000)⟩, ⟨289, false, (876379/1000000)⟩, ⟨124, false, (875939945857/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41115654307/62500000000)⟩, ⟨49, false, (838984931359/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨38, false, (1246618733407/2200000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨28, false, (1490559433553/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (341901599/781250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨345, true, (25107/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 24, 25, 26, 31, 32, 38, 42, 44, 46, 47, 50, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 61, [10, 8, 79, 27, 48], ⟨16, true, (34493/250000)⟩⟩, ⟨.polynomial 2, [14, 78, 11, 26, 46], ⟨15, true, (15827/125000)⟩⟩, ⟨.polynomial 3, [13, 26, 83, 14, 42], ⟨29, true, (57659/500000)⟩⟩, ⟨.polynomial 4, [76, 74, 75, 7, 44], ⟨126, true, (28339/250000)⟩⟩, ⟨.polynomial 5, [76, 7, 16, 75, 45], ⟨269, true, (69307/500000)⟩⟩, ⟨.polynomial 7, [18, 68, 84, 69, 52], ⟨356, true, (16213/100000)⟩⟩, ⟨.polynomial 56, [27, 32, 18, 71, 44], ⟨248, true, (95433/1000000)⟩⟩, ⟨.polynomial 8, [0, 65, 19, 66, 48], ⟨489, true, (53907/500000)⟩⟩]
def state32 : List Endpoint := [⟨489, true, (53907/500000)⟩, ⟨248, true, (95433/1000000)⟩, ⟨356, true, (16213/100000)⟩, ⟨269, true, (69307/500000)⟩, ⟨126, true, (28339/250000)⟩, ⟨29, true, (57659/500000)⟩, ⟨15, true, (15827/125000)⟩, ⟨16, true, (34493/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 57, [21, 62, 6, 10, 45], ⟨59, true, (12299/100000)⟩⟩, ⟨.polynomial 11, [19, 10, 86, 75, 43], ⟨14, true, (203189/1000000)⟩⟩, ⟨.polynomial 12, [19, 69, 24, 75, 46], ⟨48, true, (30917/250000)⟩⟩, ⟨.polynomial 13, [8, 12, 88, 23, 54], ⟨129, true, (120419/1000000)⟩⟩, ⟨.polynomial 14, [24, 31, 7, 68, 41], ⟨279, true, (27597/200000)⟩⟩, ⟨.polynomial 22, [14, 88, 1, 36, 25, 76, 53], ⟨369, true, (124391/1000000)⟩⟩, ⟨.polynomial 58, [7, 0, 6, 89, 26, 34, 53], ⟨346, true, (30757/250000)⟩⟩, ⟨.polynomial 23, [37, 72, 85, 5, 93, 88, 48], ⟨27, true, (85597/500000)⟩⟩]
def state33 : List Endpoint := [⟨27, true, (85597/500000)⟩, ⟨346, true, (30757/250000)⟩, ⟨369, true, (124391/1000000)⟩, ⟨279, true, (27597/200000)⟩, ⟨129, true, (120419/1000000)⟩, ⟨48, true, (30917/250000)⟩, ⟨14, true, (203189/1000000)⟩, ⟨59, true, (12299/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 25, [29, 73, 14, 31, 26, 76, 53], ⟨47, true, (133859/1000000)⟩⟩, ⟨.polynomial 59, [30, 35, 15, 79, 27, 69, 54], ⟨79, true, (146739/1000000)⟩⟩, ⟨.polynomial 28, [2, 96, 88], ⟨25, true, (178597/500000)⟩⟩, ⟨.polynomial 31, [98, 18, 82], ⟨13, true, (80993/250000)⟩⟩, ⟨.polynomial 33, [95, 91, 14], ⟨235, true, (34813/100000)⟩⟩, ⟨.polynomial 34, [96, 17, 84], ⟨123, true, (74839/250000)⟩⟩, ⟨.polynomial 37, [92, 9, 74], ⟨259, true, (64797/200000)⟩⟩, ⟨.polynomial 62, [31, 67], ⟨46, true, (109769/1000000)⟩⟩]
def state34 : List Endpoint := [⟨46, true, (109769/1000000)⟩, ⟨259, true, (64797/200000)⟩, ⟨123, true, (74839/250000)⟩, ⟨235, true, (34813/100000)⟩, ⟨13, true, (80993/250000)⟩, ⟨25, true, (178597/500000)⟩, ⟨79, true, (146739/1000000)⟩, ⟨47, true, (133859/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 60, [31, 54], ⟨234, true, (30751/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [76, 97, 1, 105, 34, 99, 90], ⟨368, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [76, 96, 104, 10, 39, 5], ⟨357, true, (71257/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [76, 95, 103, 107, 10, 32, 44], ⟨467, true, (36173/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [76, 22, 36, 107, 8, 26], ⟨16, true, (69199/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [76, 92, 0, 108, 18, 94, 61], ⟨468, true, (12619/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [77, 93, 1, 109, 12, 92, 48], ⟨679, true, (104691/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [75, 91, 109, 14, 108, 32, 85], ⟨179, true, (121973/1000000)⟩⟩]
def state35 : List Endpoint := [⟨179, true, (121973/1000000)⟩, ⟨679, true, (104691/1000000)⟩, ⟨468, true, (12619/125000)⟩, ⟨16, true, (69199/500000)⟩, ⟨467, true, (36173/250000)⟩, ⟨357, true, (71257/500000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨234, true, (30751/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨179, true, (121973/1000000)⟩, ⟨679, true, (104691/1000000)⟩, ⟨468, true, (12619/125000)⟩, ⟨16, true, (69199/500000)⟩, ⟨467, true, (36173/250000)⟩, ⟨357, true, (71257/500000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨234, true, (30751/250000)⟩, ⟨46, true, (109769/1000000)⟩, ⟨259, true, (64797/200000)⟩, ⟨123, true, (74839/250000)⟩, ⟨25, true, (178597/500000)⟩, ⟨346, true, (30757/250000)⟩, ⟨129, true, (120419/1000000)⟩, ⟨48, true, (30917/250000)⟩, ⟨59, true, (12299/100000)⟩, ⟨489, true, (53907/500000)⟩, ⟨356, true, (16213/100000)⟩, ⟨126, true, (28339/250000)⟩, ⟨15, true, (15827/125000)⟩, ⟨156, true, (317553/1000000)⟩, ⟨149, true, (61593/200000)⟩, ⟨245, true, (367419/1000000)⟩, ⟨56, true, (337219/1000000)⟩, ⟨249, true, (704479/1000000)⟩, ⟨35, true, (709233/1000000)⟩, ⟨347, true, (41573/250000)⟩, ⟨67, true, (151219/1000000)⟩, ⟨156, false, (683219/1000000)⟩, ⟨469, false, (627603/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨148, true, (118583/1000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (187711/250000)⟩, ⟨358, false, (729710163/1375000000)⟩, ⟨135, false, (174893/200000)⟩, ⟨349, false, (41268555833/50000000000)⟩, ⟨289, false, (876379/1000000)⟩, ⟨124, false, (875939945857/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41115654307/62500000000)⟩, ⟨49, false, (838984931359/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨38, false, (1246618733407/2200000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨28, false, (1490559433553/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (341901599/781250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨345, true, (25107/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 17, 20, 21, 23, 24, 26, 28, 30, 32, 33, 38, 40, 44, 45, 47, 48, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [31, 53, 27, 78, 14, 59, 2], ⟨478, true, (12377/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [43, 64, 19, 76, 23, 68, 62], ⟨456, true, (7257/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [43, 0, 73, 74, 26, 11], ⟨269, true, (138619/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [33, 7, 72, 75, 16, 24, 3], ⟨169, true, (37469/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [42, 60, 66, 30, 14, 77, 17], ⟨127, true, (180497/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [40, 57, 67, 10, 68, 25, 1], ⟨167, true, (16451/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [39, 61, 63, 66, 14, 29, 9], ⟨67, true, (152133/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [40, 62, 64, 67, 19, 24, 70], ⟨367, true, (27351/250000)⟩⟩]
def state36 : List Endpoint := [⟨367, true, (27351/250000)⟩, ⟨67, true, (152133/1000000)⟩, ⟨167, true, (16451/125000)⟩, ⟨127, true, (180497/1000000)⟩, ⟨169, true, (37469/250000)⟩, ⟨269, true, (138619/1000000)⟩, ⟨456, true, (7257/40000)⟩, ⟨478, true, (12377/125000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [37, 9, 64, 12, 32, 5], ⟨279, true, (27611/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [37, 3, 62, 64, 76, 75, 21], ⟨347, true, (166363/1000000)⟩⟩, ⟨.polynomial 42, [35, 56], ⟨58, true, (79563/200000)⟩⟩, ⟨.polynomial 43, [3, 64], ⟨35, true, (354627/500000)⟩⟩, ⟨.polynomial 44, [81, 13], ⟨249, true, (704541/1000000)⟩⟩, ⟨.polynomial 63, [93, 21, 85], ⟨24, true, (295769/1000000)⟩⟩, ⟨.polynomial 46, [93, 17, 77], ⟨13, true, (162199/500000)⟩⟩, ⟨.polynomial 47, [94, 91, 21], ⟨38, true, (307973/1000000)⟩⟩]
def state37 : List Endpoint := [⟨38, true, (307973/1000000)⟩, ⟨13, true, (162199/500000)⟩, ⟨24, true, (295769/1000000)⟩, ⟨249, true, (704541/1000000)⟩, ⟨35, true, (354627/500000)⟩, ⟨58, true, (79563/200000)⟩, ⟨347, true, (166363/1000000)⟩, ⟨279, true, (27611/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 48, [94, 9, 69], ⟨56, true, (338133/1000000)⟩⟩, ⟨.polynomial 49, [92, 86, 9], ⟨237, true, (73851/250000)⟩⟩, ⟨.polynomial 0, [90, 89, 16], ⟨245, true, (14697/40000)⟩⟩, ⟨.polynomial 50, [91, 88, 23], ⟨247, true, (82673/250000)⟩⟩, ⟨.polynomial 51, [90, 15, 75], ⟨125, true, (366497/1000000)⟩⟩, ⟨.polynomial 52, [91, 12, 73], ⟨259, true, (64811/200000)⟩⟩, ⟨.polynomial 53, [27, 84, 74], ⟨359, true, (164257/500000)⟩⟩, ⟨.polynomial 54, [80, 79, 23], ⟨149, true, (307973/1000000)⟩⟩]
def state38 : List Endpoint := [⟨149, true, (307973/1000000)⟩, ⟨359, true, (164257/500000)⟩, ⟨259, true, (64811/200000)⟩, ⟨125, true, (366497/1000000)⟩, ⟨247, true, (82673/250000)⟩, ⟨245, true, (14697/40000)⟩, ⟨237, true, (73851/250000)⟩, ⟨56, true, (338133/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 55, [79, 77, 18], ⟨156, true, (39701/125000)⟩⟩, ⟨.polynomial 61, [10, 8, 104, 44, 73], ⟨16, true, (69451/500000)⟩⟩, ⟨.polynomial 2, [14, 103, 11, 41, 71], ⟨15, true, (126917/1000000)⟩⟩, ⟨.polynomial 3, [13, 40, 108, 14, 67], ⟨29, true, (57731/500000)⟩⟩, ⟨.polynomial 4, [101, 99, 100, 7, 69], ⟨126, true, (907/8000)⟩⟩, ⟨.polynomial 5, [101, 7, 16, 100, 70], ⟨269, true, (34659/250000)⟩⟩, ⟨.polynomial 7, [18, 93, 109, 94, 77], ⟨356, true, (162133/1000000)⟩⟩, ⟨.polynomial 56, [38, 47, 18, 96, 69], ⟨248, true, (23863/250000)⟩⟩]
def state39 : List Endpoint := [⟨248, true, (23863/250000)⟩, ⟨356, true, (162133/1000000)⟩, ⟨269, true, (34659/250000)⟩, ⟨126, true, (907/8000)⟩, ⟨29, true, (57731/500000)⟩, ⟨15, true, (126917/1000000)⟩, ⟨16, true, (69451/500000)⟩, ⟨156, true, (39701/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨248, true, (23863/250000)⟩, ⟨356, true, (162133/1000000)⟩, ⟨269, true, (34659/250000)⟩, ⟨126, true, (907/8000)⟩, ⟨29, true, (57731/500000)⟩, ⟨15, true, (126917/1000000)⟩, ⟨16, true, (69451/500000)⟩, ⟨156, true, (39701/125000)⟩, ⟨149, true, (307973/1000000)⟩, ⟨359, true, (164257/500000)⟩, ⟨247, true, (82673/250000)⟩, ⟨245, true, (14697/40000)⟩, ⟨237, true, (73851/250000)⟩, ⟨56, true, (338133/1000000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨13, true, (162199/500000)⟩, ⟨249, true, (704541/1000000)⟩, ⟨35, true, (354627/500000)⟩, ⟨58, true, (79563/200000)⟩, ⟨347, true, (166363/1000000)⟩, ⟨67, true, (152133/1000000)⟩, ⟨478, true, (12377/125000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨679, true, (104691/1000000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨25, true, (178597/500000)⟩, ⟨346, true, (30757/250000)⟩, ⟨156, false, (683219/1000000)⟩, ⟨469, false, (627603/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨148, true, (118583/1000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (187711/250000)⟩, ⟨358, false, (729710163/1375000000)⟩, ⟨135, false, (174893/200000)⟩, ⟨349, false, (41268555833/50000000000)⟩, ⟨289, false, (876379/1000000)⟩, ⟨124, false, (875939945857/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41115654307/62500000000)⟩, ⟨49, false, (838984931359/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨38, false, (1246618733407/2200000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨28, false, (1490559433553/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (341901599/781250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨345, true, (25107/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 31, 32, 33, 38, 43, 44, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 8, [0, 57, 16, 58, 40], ⟨489, true, (4313/40000)⟩⟩, ⟨.polynomial 57, [18, 54, 6, 10, 37], ⟨59, true, (123109/1000000)⟩⟩, ⟨.polynomial 11, [17, 10, 78, 67, 35], ⟨14, true, (50951/250000)⟩⟩, ⟨.polynomial 12, [17, 61, 21, 67, 38], ⟨48, true, (61841/500000)⟩⟩, ⟨.polynomial 13, [8, 12, 80, 20, 46], ⟨129, true, (753/6250)⟩⟩, ⟨.polynomial 14, [21, 28, 7, 60, 33], ⟨279, true, (34517/250000)⟩⟩, ⟨.polynomial 22, [14, 80, 1, 32, 22, 68, 45], ⟨369, true, (62211/500000)⟩⟩, ⟨.polynomial 58, [7, 0, 6, 81, 23, 31, 45], ⟨346, true, (2461/20000)⟩⟩]
def state40 : List Endpoint := [⟨346, true, (2461/20000)⟩, ⟨369, true, (62211/500000)⟩, ⟨279, true, (34517/250000)⟩, ⟨129, true, (753/6250)⟩, ⟨48, true, (61841/500000)⟩, ⟨14, true, (50951/250000)⟩, ⟨59, true, (123109/1000000)⟩, ⟨489, true, (4313/40000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 23, [33, 64, 77, 5, 85, 80, 40], ⟨27, true, (34267/200000)⟩⟩, ⟨.polynomial 25, [26, 65, 14, 28, 24, 68, 45], ⟨47, true, (5363/40000)⟩⟩, ⟨.polynomial 59, [27, 32, 15, 71, 25, 61, 46], ⟨79, true, (73463/500000)⟩⟩, ⟨.polynomial 28, [2, 88, 80], ⟨25, true, (71467/200000)⟩⟩, ⟨.polynomial 31, [90, 18, 74], ⟨13, true, (162451/500000)⟩⟩, ⟨.polynomial 33, [87, 83, 14], ⟨235, true, (348133/1000000)⟩⟩, ⟨.polynomial 37, [83, 8, 65], ⟨259, true, (81017/250000)⟩⟩, ⟨.polynomial 62, [28, 58], ⟨46, true, (55033/500000)⟩⟩]
def state41 : List Endpoint := [⟨46, true, (55033/500000)⟩, ⟨259, true, (81017/250000)⟩, ⟨235, true, (348133/1000000)⟩, ⟨13, true, (162451/500000)⟩, ⟨25, true, (71467/200000)⟩, ⟨79, true, (73463/500000)⟩, ⟨47, true, (5363/40000)⟩, ⟨27, true, (34267/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 60, [28, 45], ⟨234, true, (30753/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [67, 88, 1, 96, 31, 90, 81], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [67, 87, 95, 9, 35, 4], ⟨357, true, (142517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [67, 86, 94, 98, 9, 29, 40], ⟨467, true, (72391/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [67, 21, 33, 98, 7, 25], ⟨16, true, (17391/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [67, 83, 0, 99, 17, 85, 52], ⟨468, true, (50477/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [68, 84, 1, 100, 11, 83, 44], ⟨679, true, (104719/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [66, 82, 100, 13, 99, 31, 76], ⟨179, true, (60987/500000)⟩⟩]
def state42 : List Endpoint := [⟨179, true, (60987/500000)⟩, ⟨679, true, (104719/1000000)⟩, ⟨468, true, (50477/500000)⟩, ⟨16, true, (17391/125000)⟩, ⟨467, true, (72391/500000)⟩, ⟨357, true, (142517/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨234, true, (30753/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [54, 76, 44, 101, 20, 82, 2], ⟨478, true, (49509/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [66, 87, 28, 99, 36, 91, 85], ⟨456, true, (90713/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [66, 0, 96, 97, 42, 11], ⟨269, true, (69319/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [56, 7, 95, 98, 22, 35, 3], ⟨169, true, (937/6250)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [62, 79, 89, 9, 90, 35, 0], ⟨167, true, (16453/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [61, 83, 85, 88, 13, 42, 8], ⟨67, true, (152603/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [62, 84, 86, 89, 22, 31, 92], ⟨367, true, (3419/31250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [59, 8, 86, 11, 47, 4], ⟨279, true, (1381/10000)⟩⟩]
def state43 : List Endpoint := [⟨279, true, (1381/10000)⟩, ⟨367, true, (3419/31250)⟩, ⟨67, true, (152603/1000000)⟩, ⟨167, true, (16453/125000)⟩, ⟨169, true, (937/6250)⟩, ⟨269, true, (69319/500000)⟩, ⟨456, true, (90713/500000)⟩, ⟨478, true, (49509/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨279, true, (1381/10000)⟩, ⟨367, true, (3419/31250)⟩, ⟨67, true, (152603/1000000)⟩, ⟨167, true, (16453/125000)⟩, ⟨456, true, (90713/500000)⟩, ⟨478, true, (49509/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨679, true, (104719/1000000)⟩, ⟨468, true, (50477/500000)⟩, ⟨16, true, (17391/125000)⟩, ⟨467, true, (72391/500000)⟩, ⟨357, true, (142517/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨234, true, (30753/250000)⟩, ⟨46, true, (55033/500000)⟩, ⟨25, true, (71467/200000)⟩, ⟨346, true, (2461/20000)⟩, ⟨129, true, (753/6250)⟩, ⟨59, true, (123109/1000000)⟩, ⟨489, true, (4313/40000)⟩, ⟨15, true, (126917/1000000)⟩, ⟨35, true, (354627/500000)⟩, ⟨156, false, (683219/1000000)⟩, ⟨469, false, (627603/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (187711/250000)⟩, ⟨358, false, (729710163/1375000000)⟩, ⟨135, false, (174893/200000)⟩, ⟨349, false, (41268555833/50000000000)⟩, ⟨289, false, (876379/1000000)⟩, ⟨124, false, (875939945857/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (838984931359/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨38, false, (1246618733407/2200000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨28, false, (1490559433553/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (341901599/781250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨345, true, (25107/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 24, 27, 30, 31, 37, 49, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [22, 3, 44, 46, 57, 56, 16], ⟨347, true, (83189/500000)⟩⟩, ⟨.polynomial 42, [22, 39], ⟨58, true, (397827/1000000)⟩⟩, ⟨.polynomial 43, [3, 46], ⟨35, true, (354629/500000)⟩⟩, ⟨.polynomial 44, [62, 10], ⟨249, true, (704569/1000000)⟩⟩, ⟨.polynomial 63, [73, 18, 66], ⟨24, true, (148033/500000)⟩⟩, ⟨.polynomial 46, [73, 14, 58], ⟨13, true, (40641/125000)⟩⟩, ⟨.polynomial 47, [74, 71, 18], ⟨38, true, (153987/500000)⟩⟩, ⟨.polynomial 48, [74, 9, 51], ⟨56, true, (338603/1000000)⟩⟩]
def state44 : List Endpoint := [⟨56, true, (338603/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨13, true, (40641/125000)⟩, ⟨24, true, (148033/500000)⟩, ⟨249, true, (704569/1000000)⟩, ⟨35, true, (354629/500000)⟩, ⟨58, true, (397827/1000000)⟩, ⟨347, true, (83189/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 49, [72, 67, 9], ⟨237, true, (18463/62500)⟩⟩, ⟨.polynomial 50, [71, 68, 19], ⟨247, true, (165391/500000)⟩⟩, ⟨.polynomial 52, [70, 10, 53], ⟨259, true, (3241/10000)⟩⟩, ⟨.polynomial 53, [22, 63, 54], ⟨359, true, (328517/1000000)⟩⟩, ⟨.polynomial 54, [60, 59, 18], ⟨149, true, (153987/500000)⟩⟩, ⟨.polynomial 55, [59, 57, 16], ⟨156, true, (39703/125000)⟩⟩, ⟨.polynomial 61, [8, 6, 82, 34, 54], ⟨16, true, (139391/1000000)⟩⟩, ⟨.polynomial 2, [12, 81, 9, 33, 52], ⟨15, true, (127071/1000000)⟩⟩]
def state45 : List Endpoint := [⟨15, true, (127071/1000000)⟩, ⟨16, true, (139391/1000000)⟩, ⟨156, true, (39703/125000)⟩, ⟨149, true, (153987/500000)⟩, ⟨359, true, (328517/1000000)⟩, ⟨259, true, (3241/10000)⟩, ⟨247, true, (165391/500000)⟩, ⟨237, true, (18463/62500)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 3, [11, 33, 86, 12, 49], ⟨29, true, (115527/1000000)⟩⟩, ⟨.polynomial 5, [79, 6, 13, 78, 51], ⟨269, true, (69323/500000)⟩⟩, ⟨.polynomial 7, [15, 71, 86, 72, 57], ⟨356, true, (81067/500000)⟩⟩, ⟨.polynomial 56, [32, 38, 15, 74, 50], ⟨248, true, (47729/500000)⟩⟩, ⟨.polynomial 8, [0, 69, 16, 70, 54], ⟨489, true, (107829/1000000)⟩⟩, ⟨.polynomial 57, [18, 66, 5, 9, 51], ⟨59, true, (123167/1000000)⟩⟩, ⟨.polynomial 11, [16, 9, 88, 78, 49], ⟨14, true, (20413/100000)⟩⟩, ⟨.polynomial 12, [16, 73, 21, 78, 52], ⟨48, true, (24737/200000)⟩⟩]
def state46 : List Endpoint := [⟨48, true, (24737/200000)⟩, ⟨14, true, (20413/100000)⟩, ⟨59, true, (123167/1000000)⟩, ⟨489, true, (107829/1000000)⟩, ⟨248, true, (47729/500000)⟩, ⟨356, true, (81067/500000)⟩, ⟨269, true, (69323/500000)⟩, ⟨29, true, (115527/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 13, [7, 11, 90, 20, 59], ⟨129, true, (120507/1000000)⟩⟩, ⟨.polynomial 14, [21, 32, 7, 72, 48], ⟨279, true, (69053/500000)⟩⟩, ⟨.polynomial 22, [13, 90, 1, 42, 22, 79, 59], ⟨369, true, (124431/1000000)⟩⟩, ⟨.polynomial 58, [7, 0, 6, 91, 23, 39, 59], ⟨346, true, (123057/1000000)⟩⟩, ⟨.polynomial 23, [43, 76, 88, 5, 95, 91, 54], ⟨27, true, (42853/250000)⟩⟩, ⟨.polynomial 25, [26, 77, 13, 28, 23, 80, 59], ⟨47, true, (16773/125000)⟩⟩, ⟨.polynomial 59, [27, 36, 14, 82, 24, 73, 60], ⟨79, true, (147021/1000000)⟩⟩, ⟨.polynomial 31, [99, 16, 84], ⟨13, true, (325391/1000000)⟩⟩]
def state47 : List Endpoint := [⟨13, true, (325391/1000000)⟩, ⟨79, true, (147021/1000000)⟩, ⟨47, true, (16773/125000)⟩, ⟨27, true, (42853/250000)⟩, ⟨346, true, (123057/1000000)⟩, ⟨369, true, (124431/1000000)⟩, ⟨279, true, (69053/500000)⟩, ⟨129, true, (120507/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨13, true, (325391/1000000)⟩, ⟨79, true, (147021/1000000)⟩, ⟨47, true, (16773/125000)⟩, ⟨27, true, (42853/250000)⟩, ⟨346, true, (123057/1000000)⟩, ⟨279, true, (69053/500000)⟩, ⟨129, true, (120507/1000000)⟩, ⟨48, true, (24737/200000)⟩, ⟨59, true, (123167/1000000)⟩, ⟨489, true, (107829/1000000)⟩, ⟨356, true, (81067/500000)⟩, ⟨15, true, (127071/1000000)⟩, ⟨156, true, (39703/125000)⟩, ⟨149, true, (153987/500000)⟩, ⟨247, true, (165391/500000)⟩, ⟨237, true, (18463/62500)⟩, ⟨56, true, (338603/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨249, true, (704569/1000000)⟩, ⟨35, true, (354629/500000)⟩, ⟨67, true, (152603/1000000)⟩, ⟨456, true, (90713/500000)⟩, ⟨478, true, (49509/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨468, true, (50477/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨156, false, (683219/1000000)⟩, ⟨469, false, (627603/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨135, false, (174893/200000)⟩, ⟨349, false, (41268555833/50000000000)⟩, ⟨289, false, (876379/1000000)⟩, ⟨124, false, (875939945857/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (838984931359/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨28, false, (1490559433553/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨345, true, (25107/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 13, 16, 18, 19, 22, 23, 24, 25, 28, 29, 34, 36, 37, 38, 40, 44, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 33, [63, 61, 10], ⟨235, true, (174067/500000)⟩⟩, ⟨.polynomial 37, [61, 6, 45], ⟨259, true, (162053/500000)⟩⟩, ⟨.polynomial 62, [18, 40], ⟨46, true, (110219/1000000)⟩⟩, ⟨.polynomial 60, [18, 31], ⟨234, true, (61507/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [47, 64, 70, 7, 23, 3], ⟨357, true, (71259/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [47, 63, 69, 73, 7, 19, 27], ⟨467, true, (144817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [47, 16, 22, 73, 6, 17], ⟨16, true, (139509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [47, 61, 0, 74, 8, 60, 30], ⟨679, true, (26183/250000)⟩⟩]
def state48 : List Endpoint := [⟨679, true, (26183/250000)⟩, ⟨16, true, (139509/1000000)⟩, ⟨467, true, (144817/1000000)⟩, ⟨357, true, (71259/500000)⟩, ⟨234, true, (61507/500000)⟩, ⟨46, true, (110219/1000000)⟩, ⟨259, true, (162053/500000)⟩, ⟨235, true, (174067/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [37, 53, 28, 74, 15, 59, 32], ⟨478, true, (99019/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [45, 30, 70, 71, 27, 7], ⟨269, true, (138647/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [38, 4, 69, 72, 16, 23, 33], ⟨169, true, (74969/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [42, 55, 64, 6, 65, 23, 0], ⟨167, true, (131629/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [42, 59, 61, 64, 9, 28, 5], ⟨67, true, (76423/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [43, 60, 62, 65, 17, 23, 67], ⟨367, true, (109409/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [41, 6, 62, 8, 32, 4], ⟨279, true, (3453/25000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [41, 3, 60, 62, 72, 71, 19], ⟨347, true, (83191/500000)⟩⟩]
def state49 : List Endpoint := [⟨347, true, (83191/500000)⟩, ⟨279, true, (3453/25000)⟩, ⟨367, true, (109409/1000000)⟩, ⟨67, true, (76423/500000)⟩, ⟨167, true, (131629/1000000)⟩, ⟨169, true, (74969/500000)⟩, ⟨269, true, (138647/1000000)⟩, ⟨478, true, (99019/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 43, [2, 61], ⟨35, true, (709259/1000000)⟩⟩, ⟨.polynomial 44, [76, 9], ⟨249, true, (352291/500000)⟩⟩, ⟨.polynomial 63, [86, 15, 80], ⟨24, true, (296219/1000000)⟩⟩, ⟨.polynomial 46, [86, 12, 73], ⟨13, true, (325509/1000000)⟩⟩, ⟨.polynomial 48, [86, 7, 65], ⟨56, true, (169423/500000)⟩⟩, ⟨.polynomial 50, [83, 80, 15], ⟨247, true, (330817/1000000)⟩⟩, ⟨.polynomial 52, [82, 7, 66], ⟨259, true, (8103/25000)⟩⟩, ⟨.polynomial 53, [18, 76, 67], ⟨359, true, (164259/500000)⟩⟩]
def state50 : List Endpoint := [⟨359, true, (164259/500000)⟩, ⟨259, true, (8103/25000)⟩, ⟨247, true, (330817/1000000)⟩, ⟨56, true, (169423/500000)⟩, ⟨13, true, (325509/1000000)⟩, ⟨24, true, (296219/1000000)⟩, ⟨249, true, (352291/500000)⟩, ⟨35, true, (709259/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 55, [71, 69, 12], ⟨156, true, (317629/1000000)⟩⟩, ⟨.polynomial 61, [5, 4, 92, 36, 66], ⟨16, true, (27929/200000)⟩⟩, ⟨.polynomial 2, [9, 91, 6, 34, 65], ⟨15, true, (2543/20000)⟩⟩, ⟨.polynomial 3, [8, 33, 96, 9, 62], ⟨29, true, (57779/500000)⟩⟩, ⟨.polynomial 5, [90, 5, 10, 89, 64], ⟨269, true, (138651/1000000)⟩⟩, ⟨.polynomial 56, [25, 38, 11, 84, 62], ⟨248, true, (4773/50000)⟩⟩, ⟨.polynomial 8, [0, 80, 12, 81, 66], ⟨489, true, (107831/1000000)⟩⟩, ⟨.polynomial 57, [14, 77, 4, 7, 63], ⟨59, true, (123197/1000000)⟩⟩]
def state51 : List Endpoint := [⟨59, true, (123197/1000000)⟩, ⟨489, true, (107831/1000000)⟩, ⟨248, true, (4773/50000)⟩, ⟨269, true, (138651/1000000)⟩, ⟨29, true, (57779/500000)⟩, ⟨15, true, (2543/20000)⟩, ⟨16, true, (27929/200000)⟩, ⟨156, true, (317629/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨59, true, (123197/1000000)⟩, ⟨489, true, (107831/1000000)⟩, ⟨248, true, (4773/50000)⟩, ⟨269, true, (138651/1000000)⟩, ⟨29, true, (57779/500000)⟩, ⟨15, true, (2543/20000)⟩, ⟨16, true, (27929/200000)⟩, ⟨156, true, (317629/1000000)⟩, ⟨359, true, (164259/500000)⟩, ⟨247, true, (330817/1000000)⟩, ⟨56, true, (169423/500000)⟩, ⟨13, true, (325509/1000000)⟩, ⟨249, true, (352291/500000)⟩, ⟨35, true, (709259/1000000)⟩, ⟨347, true, (83191/500000)⟩, ⟨478, true, (99019/1000000)⟩, ⟨357, true, (71259/500000)⟩, ⟨234, true, (61507/500000)⟩, ⟨235, true, (174067/500000)⟩, ⟨346, true, (123057/1000000)⟩, ⟨356, true, (81067/500000)⟩, ⟨149, true, (153987/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨456, true, (90713/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨156, false, (683219/1000000)⟩, ⟨469, false, (627603/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨135, false, (174893/200000)⟩, ⟨349, false, (41268555833/50000000000)⟩, ⟨289, false, (876379/1000000)⟩, ⟨124, false, (875939945857/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (838984931359/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨28, false, (1490559433553/2750000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨345, true, (25107/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 23, 27, 28, 31, 36, 42, 45, 49, 53, 55, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 13, [4, 21, 63, 12, 36], ⟨129, true, (3013/25000)⟩⟩, ⟨.polynomial 22, [22, 62, 0, 20, 13, 53, 35], ⟨369, true, (31109/250000)⟩⟩, ⟨.polynomial 58, [4, 0, 3, 63, 14, 27, 35], ⟨346, true, (6153/50000)⟩⟩, ⟨.polynomial 25, [16, 50, 8, 17, 14, 53, 34], ⟨47, true, (839/6250)⟩⟩, ⟨.polynomial 59, [17, 28, 9, 55, 15, 46, 35], ⟨79, true, (147071/1000000)⟩⟩, ⟨.polynomial 31, [70, 11, 57], ⟨13, true, (65129/200000)⟩⟩, ⟨.polynomial 62, [16, 43], ⟨46, true, (55149/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [48, 63, 69, 73, 3, 16, 22], ⟨467, true, (72417/500000)⟩⟩]
def state52 : List Endpoint := [⟨467, true, (72417/500000)⟩, ⟨46, true, (55149/500000)⟩, ⟨13, true, (65129/200000)⟩, ⟨79, true, (147071/1000000)⟩, ⟨47, true, (839/6250)⟩, ⟨346, true, (6153/50000)⟩, ⟨369, true, (31109/250000)⟩, ⟨129, true, (3013/25000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [48, 28, 18, 73, 2, 13], ⟨16, true, (69853/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [48, 61, 0, 74, 4, 60, 33], ⟨679, true, (104739/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [38, 2, 67, 70, 9, 31, 34], ⟨169, true, (149947/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [41, 53, 62, 27, 63, 18, 0], ⟨167, true, (131631/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [41, 57, 59, 62, 5, 22, 3], ⟨67, true, (38243/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [42, 58, 60, 63, 10, 33, 65], ⟨367, true, (10941/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [41, 4, 60, 6, 26, 17], ⟨279, true, (138131/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [41, 3, 58, 60, 70, 69, 12], ⟨347, true, (33277/200000)⟩⟩]
def state53 : List Endpoint := [⟨347, true, (33277/200000)⟩, ⟨279, true, (138131/1000000)⟩, ⟨367, true, (10941/100000)⟩, ⟨67, true, (38243/250000)⟩, ⟨167, true, (131631/1000000)⟩, ⟨169, true, (149947/1000000)⟩, ⟨679, true, (104739/1000000)⟩, ⟨16, true, (69853/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 43, [2, 59], ⟨35, true, (35463/50000)⟩⟩, ⟨.polynomial 44, [74, 7], ⟨249, true, (704589/1000000)⟩⟩, ⟨.polynomial 63, [84, 11, 78], ⟨24, true, (148149/500000)⟩⟩, ⟨.polynomial 46, [84, 10, 71], ⟨13, true, (162853/500000)⟩⟩, ⟨.polynomial 48, [84, 7, 63], ⟨56, true, (84743/250000)⟩⟩, ⟨.polynomial 50, [81, 78, 13], ⟨247, true, (165417/500000)⟩⟩, ⟨.polynomial 52, [80, 7, 64], ⟨259, true, (324131/1000000)⟩⟩, ⟨.polynomial 61, [3, 2, 88, 28, 63], ⟨16, true, (139777/1000000)⟩⟩]
def state54 : List Endpoint := [⟨16, true, (139777/1000000)⟩, ⟨259, true, (324131/1000000)⟩, ⟨247, true, (165417/500000)⟩, ⟨56, true, (84743/250000)⟩, ⟨13, true, (162853/500000)⟩, ⟨24, true, (148149/500000)⟩, ⟨249, true, (704589/1000000)⟩, ⟨35, true, (35463/50000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 2, [7, 87, 4, 24, 62], ⟨15, true, (127191/1000000)⟩⟩, ⟨.polynomial 3, [6, 24, 92, 7, 59], ⟨29, true, (57787/500000)⟩⟩, ⟨.polynomial 5, [86, 3, 8, 85, 61], ⟨269, true, (138653/1000000)⟩⟩, ⟨.polynomial 56, [44, 28, 9, 80, 59], ⟨248, true, (95461/1000000)⟩⟩, ⟨.polynomial 8, [0, 76, 10, 77, 63], ⟨489, true, (13479/125000)⟩⟩, ⟨.polynomial 57, [12, 73, 4, 37, 60], ⟨59, true, (123213/1000000)⟩⟩, ⟨.polynomial 13, [4, 51, 93, 12, 66], ⟨129, true, (120527/1000000)⟩⟩, ⟨.polynomial 22, [52, 92, 0, 28, 13, 83, 65], ⟨369, true, (62219/500000)⟩⟩]
def state55 : List Endpoint := [⟨369, true, (62219/500000)⟩, ⟨129, true, (120527/1000000)⟩, ⟨59, true, (123213/1000000)⟩, ⟨489, true, (13479/125000)⟩, ⟨248, true, (95461/1000000)⟩, ⟨269, true, (138653/1000000)⟩, ⟨29, true, (57787/500000)⟩, ⟨15, true, (127191/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨369, true, (62219/500000)⟩, ⟨129, true, (120527/1000000)⟩, ⟨59, true, (123213/1000000)⟩, ⟨489, true, (13479/125000)⟩, ⟨248, true, (95461/1000000)⟩, ⟨269, true, (138653/1000000)⟩, ⟨15, true, (127191/1000000)⟩, ⟨16, true, (139777/1000000)⟩, ⟨247, true, (165417/500000)⟩, ⟨56, true, (84743/250000)⟩, ⟨13, true, (162853/500000)⟩, ⟨249, true, (704589/1000000)⟩, ⟨35, true, (35463/50000)⟩, ⟨347, true, (33277/200000)⟩, ⟨478, true, (99019/1000000)⟩, ⟨357, true, (71259/500000)⟩, ⟨235, true, (174067/500000)⟩, ⟨356, true, (81067/500000)⟩, ⟨149, true, (153987/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨456, true, (90713/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨469, false, (627603/1000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨135, false, (174893/200000)⟩, ⟨289, false, (876379/1000000)⟩, ⟨124, false, (875939945857/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (838984931359/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨28, false, (1490559433553/2750000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 14, 15, 16, 47, 48, 50, 52, 53, 54, 55, 56, 57, 59, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 58, [4, 0, 3, 50, 11, 22, 26], ⟨346, true, (123061/1000000)⟩⟩, ⟨.polynomial 25, [13, 41, 7, 14, 11, 42, 26], ⟨47, true, (13427/100000)⟩⟩, ⟨.polynomial 59, [14, 23, 8, 44, 12, 37, 27], ⟨79, true, (18387/125000)⟩⟩, ⟨.polynomial 31, [57, 10, 46], ⟨13, true, (325777/1000000)⟩⟩, ⟨.polynomial 62, [13, 34], ⟨46, true, (110339/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [39, 50, 56, 60, 3, 13, 19], ⟨467, true, (72421/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [39, 23, 15, 60, 2, 12], ⟨16, true, (4369/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [39, 50, 0, 61, 4, 49, 28], ⟨679, true, (104743/1000000)⟩⟩]
def state56 : List Endpoint := [⟨679, true, (104743/1000000)⟩, ⟨16, true, (4369/31250)⟩, ⟨467, true, (72421/500000)⟩, ⟨46, true, (110339/1000000)⟩, ⟨13, true, (325777/1000000)⟩, ⟨79, true, (18387/125000)⟩, ⟨47, true, (13427/100000)⟩, ⟨346, true, (123061/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [32, 46, 48, 49, 3, 17, 1], ⟨67, true, (153037/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [32, 1, 48, 3, 20, 14], ⟨279, true, (138137/1000000)⟩⟩, ⟨.polynomial 44, [56, 2], ⟨249, true, (704593/1000000)⟩⟩, ⟨.polynomial 63, [66, 6, 60], ⟨24, true, (296339/1000000)⟩⟩, ⟨.polynomial 46, [66, 5, 55], ⟨13, true, (20363/62500)⟩⟩, ⟨.polynomial 48, [66, 4, 49], ⟨56, true, (339037/1000000)⟩⟩, ⟨.polynomial 50, [63, 60, 8], ⟨247, true, (165421/500000)⟩⟩, ⟨.polynomial 52, [62, 5, 50], ⟨259, true, (324137/1000000)⟩⟩]
def state57 : List Endpoint := [⟨259, true, (324137/1000000)⟩, ⟨247, true, (165421/500000)⟩, ⟨56, true, (339037/1000000)⟩, ⟨13, true, (20363/62500)⟩, ⟨24, true, (296339/1000000)⟩, ⟨249, true, (704593/1000000)⟩, ⟨279, true, (138137/1000000)⟩, ⟨67, true, (153037/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 61, [3, 2, 70, 22, 49], ⟨16, true, (27969/200000)⟩⟩, ⟨.polynomial 2, [29, 69, 4, 19, 48], ⟨15, true, (31803/250000)⟩⟩, ⟨.polynomial 3, [6, 19, 74, 7, 45], ⟨29, true, (115583/1000000)⟩⟩, ⟨.polynomial 5, [68, 3, 8, 67, 47], ⟨269, true, (69327/500000)⟩⟩, ⟨.polynomial 13, [1, 38, 72, 9, 49], ⟨129, true, (120531/1000000)⟩⟩, ⟨.polynomial 14, [10, 13, 1, 60, 44], ⟨279, true, (69069/500000)⟩⟩, ⟨.polynomial 22, [40, 72, 1, 21, 11, 65, 49], ⟨369, true, (124439/1000000)⟩⟩, ⟨.polynomial 25, [35, 63, 5, 36, 10, 64, 48], ⟨47, true, (33571/250000)⟩⟩]
def state58 : List Endpoint := [⟨47, true, (33571/250000)⟩, ⟨369, true, (124439/1000000)⟩, ⟨279, true, (69069/500000)⟩, ⟨129, true, (120531/1000000)⟩, ⟨269, true, (69327/500000)⟩, ⟨29, true, (115583/1000000)⟩, ⟨15, true, (31803/250000)⟩, ⟨16, true, (27969/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨47, true, (33571/250000)⟩, ⟨369, true, (124439/1000000)⟩, ⟨279, true, (69069/500000)⟩, ⟨269, true, (69327/500000)⟩, ⟨15, true, (31803/250000)⟩, ⟨16, true, (27969/200000)⟩, ⟨247, true, (165421/500000)⟩, ⟨56, true, (339037/1000000)⟩, ⟨13, true, (20363/62500)⟩, ⟨249, true, (704593/1000000)⟩, ⟨35, true, (35463/50000)⟩, ⟨478, true, (99019/1000000)⟩, ⟨357, true, (71259/500000)⟩, ⟨235, true, (174067/500000)⟩, ⟨356, true, (81067/500000)⟩, ⟨149, true, (153987/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨456, true, (90713/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨469, false, (627603/1000000)⟩, ⟨135, false, (174893/200000)⟩, ⟨245, false, (69/100)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨28, false, (1490559433553/2750000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 4, 6, 7, 9, 10, 11, 13, 36, 38, 39, 40, 41, 42, 43, 44, 45, 47, 49, 52, 56, 57, 58, 59, 61, 63, 64, 66, 67, 68, 69, 71, 72, 73, 74, 75, 78, 79, 81] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 59, [10, 18, 4, 29, 8, 25, 20], ⟨79, true, (147109/1000000)⟩⟩, ⟨.polynomial 31, [39, 6, 31], ⟨13, true, (65169/200000)⟩⟩, ⟨.polynomial 64, [38, 5, 3], ⟨239, true, (356093/1000000)⟩⟩, ⟨.polynomial 37, [36, 5, 28], ⟨259, true, (162069/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [28, 36, 41, 43, 4, 10, 15], ⟨467, true, (28969/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [28, 19, 12, 43, 3, 9], ⟨16, true, (139861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [28, 36, 0, 44, 5, 35, 24], ⟨679, true, (20949/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [28, 24, 41, 42, 16, 3], ⟨269, true, (27731/200000)⟩⟩]
def state59 : List Endpoint := [⟨269, true, (27731/200000)⟩, ⟨679, true, (20949/200000)⟩, ⟨16, true, (139861/1000000)⟩, ⟨467, true, (28969/200000)⟩, ⟨259, true, (162069/500000)⟩, ⟨239, true, (356093/1000000)⟩, ⟨13, true, (65169/200000)⟩, ⟨79, true, (147109/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [27, 1, 35, 3, 17, 0], ⟨279, true, (6907/50000)⟩⟩]
def state60 : List Endpoint := [⟨279, true, (6907/50000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-153987/500000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-35463/50000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-65169/200000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-174067/500000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-356093/1000000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-704593/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-153987/500000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-27731/200000),[])]
def factor11 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-71259/500000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-6907/50000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
def factor16 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation19
def factor19 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor20 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-162069/500000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor24 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (35463/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((35463/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (65169/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((65169/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (174067/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((174067/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (356093/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((356093/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (704593/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((704593/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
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
  · have he := hb (⟨269, true, (27731/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((27731/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (71259/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((71259/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (6907/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((6907/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation19.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation19.rel.index facts true).getD [] = (CoordinateRelation19.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.rel.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨259, true, (162069/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((162069/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((124169/1000000),(125663/250000)), ((4949/40000),(51691/100000)), ((543203/1000000),(21817/25000)), ((106131/250000),(21817/25000)), ((214331/500000),(21817/25000)), ((532111/1000000),(875831/1000000)), ((131179/500000),(160697/250000)), ((124169/1000000),(456531/1000000)), ((63307/250000),(365223/500000)), ((546459/1000000),(220/251)), ((724327/1000000),1), ((142563/1000000),(31657/55000)), ((4949/40000),(33011/62500)), ((156631/200000),1)]

def box0 : Box := [((30963/250000),(251763/500000)), ((123621/1000000),(129593/250000)), ((541127/1000000),(174889/200000)), ((424473/1000000),(174893/200000)), ((84917/200000),(174893/200000)), ((106193/200000),(219037/250000)), ((50779/200000),(128941/200000)), ((30963/250000),(457289/1000000)), ((111543/500000),(367167/500000)), ((272879/500000),(220/251)), ((708143/1000000),1), ((66877/500000),(31657/55000)), ((123621/1000000),(264163/500000)), ((186553/250000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(66877/500000)⟩, ⟨1,2,true,(541127/1000000)⟩, ⟨2,0,false,(251763/500000)⟩, ⟨3,1,false,(526331/1000000)⟩, ⟨4,1,false,(129593/250000)⟩, ⟨5,12,false,(264163/500000)⟩, ⟨5,13,true,(186553/250000)⟩, ⟨6,2,false,(174889/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((30963/250000),(251763/500000)), ((123621/1000000),(129593/250000)), ((541127/1000000),(174889/200000)), ((424473/1000000),(174893/200000)), ((84917/200000),(174893/200000)), ((106193/200000),(219037/250000)), ((65569/250000),(644677/1000000)), ((123863/1000000),(457289/1000000)), ((252799/1000000),(146389/200000)), ((273009/500000),(220/251)), ((22427/31250),1), ((66877/500000),(31657/55000)), ((123621/1000000),(264163/500000)), ((195669/250000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(22427/31250)⟩, ⟨7,13,true,(195669/250000)⟩, ⟨8,7,true,(123863/1000000)⟩, ⟨9,6,false,(644677/1000000)⟩, ⟨10,6,true,(65569/250000)⟩, ⟨11,8,false,(146389/200000)⟩, ⟨12,8,true,(252799/1000000)⟩, ⟨13,9,true,(273009/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123863/1000000),(251763/500000)), ((123621/1000000),(129593/250000)), ((16929/31250),(174889/200000)), ((424473/1000000),(174889/200000)), ((84917/200000),(174889/200000)), ((530979/1000000),(876137/1000000)), ((65569/250000),(644677/1000000)), ((123863/1000000),(456979/1000000)), ((252799/1000000),(146389/200000)), ((273009/500000),(220/251)), ((22427/31250),1), ((71073/500000),(31657/55000)), ((123621/1000000),(264163/500000)), ((195669/250000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(456979/1000000)⟩, ⟨15,4,false,(174889/200000)⟩, ⟨16,0,true,(123863/1000000)⟩, ⟨17,5,false,(876137/1000000)⟩, ⟨18,3,false,(174889/200000)⟩, ⟨19,5,true,(530979/1000000)⟩, ⟨0,11,true,(71073/500000)⟩, ⟨1,2,true,(16929/31250)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123863/1000000),(503507/1000000)), ((123621/1000000),(32397/62500)), ((16929/31250),(873003/1000000)), ((424473/1000000),(174889/200000)), ((428157/1000000),(174889/200000)), ((530979/1000000),(876137/1000000)), ((65569/250000),(321599/500000)), ((62051/500000),(456979/1000000)), ((252799/1000000),(731749/1000000)), ((273009/500000),(220/251)), ((28903/40000),1), ((71073/500000),(31657/55000)), ((123621/1000000),(264163/500000)), ((195669/250000),1)]
def cutGroup3 : List Cut := [⟨2,0,false,(503507/1000000)⟩, ⟨4,1,false,(32397/62500)⟩, ⟨20,4,true,(428157/1000000)⟩, ⟨6,2,false,(873003/1000000)⟩, ⟨6,10,true,(28903/40000)⟩, ⟨8,7,true,(62051/500000)⟩, ⟨9,6,false,(321599/500000)⟩, ⟨11,8,false,(731749/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((62051/500000),(503507/1000000)), ((123703/1000000),(32397/62500)), ((16929/31250),(873003/1000000)), ((424473/1000000),(873003/1000000)), ((428157/1000000),(873003/1000000)), ((530979/1000000),(437949/500000)), ((65569/250000),(321599/500000)), ((62051/500000),(228433/500000)), ((252799/1000000),(731749/1000000)), ((546043/1000000),(220/251)), ((28903/40000),1), ((71073/500000),(31657/55000)), ((123703/1000000),(264163/500000)), ((195669/250000),1)]
def cutGroup4 : List Cut := [⟨13,9,true,(546043/1000000)⟩, ⟨14,7,false,(228433/500000)⟩, ⟨15,4,false,(873003/1000000)⟩, ⟨16,0,true,(62051/500000)⟩, ⟨17,5,false,(437949/500000)⟩, ⟨21,12,true,(123703/1000000)⟩, ⟨22,1,true,(123703/1000000)⟩, ⟨18,3,false,(873003/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((24823/200000),(125663/250000)), ((123703/1000000),(51691/100000)), ((543203/1000000),(873003/1000000)), ((424513/1000000),(873003/1000000)), ((428157/1000000),(873003/1000000)), ((531901/1000000),(437949/500000)), ((65569/250000),(321599/500000)), ((62051/500000),(228433/500000)), ((252799/1000000),(731749/1000000)), ((546043/1000000),(220/251)), ((28903/40000),1), ((142563/1000000),(31657/55000)), ((123703/1000000),(33011/62500)), ((195669/250000),1)]
def cutGroup5 : List Cut := [⟨23,3,true,(424513/1000000)⟩, ⟨19,5,true,(531901/1000000)⟩, ⟨24,0,true,(24823/200000)⟩, ⟨0,11,true,(142563/1000000)⟩, ⟨1,2,true,(543203/1000000)⟩, ⟨2,0,false,(125663/250000)⟩, ⟨4,1,false,(51691/100000)⟩, ⟨5,12,false,(33011/62500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((24823/200000),(125663/250000)), ((123703/1000000),(51691/100000)), ((543203/1000000),(21817/25000)), ((424513/1000000),(873003/1000000)), ((214331/500000),(873003/1000000)), ((531901/1000000),(175177/200000)), ((131179/500000),(160697/250000)), ((124169/1000000),(228433/500000)), ((252799/1000000),(731749/1000000)), ((546043/1000000),(220/251)), ((724327/1000000),1), ((142563/1000000),(31657/55000)), ((123703/1000000),(33011/62500)), ((156631/200000),1)]
def cutGroup6 : List Cut := [⟨20,4,true,(214331/500000)⟩, ⟨6,2,false,(21817/25000)⟩, ⟨6,10,true,(724327/1000000)⟩, ⟨7,13,true,(156631/200000)⟩, ⟨25,5,false,(175177/200000)⟩, ⟨8,7,true,(124169/1000000)⟩, ⟨9,6,false,(160697/250000)⟩, ⟨10,6,true,(131179/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124169/1000000),(125663/250000)), ((123703/1000000),(51691/100000)), ((543203/1000000),(21817/25000)), ((424513/1000000),(873003/1000000)), ((214331/500000),(21817/25000)), ((531901/1000000),(875831/1000000)), ((131179/500000),(160697/250000)), ((124169/1000000),(456531/1000000)), ((63307/250000),(365223/500000)), ((546459/1000000),(220/251)), ((724327/1000000),1), ((142563/1000000),(31657/55000)), ((4949/40000),(33011/62500)), ((156631/200000),1)]
def cutGroup7 : List Cut := [⟨11,8,false,(365223/500000)⟩, ⟨12,8,true,(63307/250000)⟩, ⟨13,9,true,(546459/1000000)⟩, ⟨14,7,false,(456531/1000000)⟩, ⟨15,4,false,(21817/25000)⟩, ⟨16,0,true,(124169/1000000)⟩, ⟨17,5,false,(875831/1000000)⟩, ⟨21,12,true,(4949/40000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨22,1,true,(4949/40000)⟩, ⟨18,3,false,(21817/25000)⟩, ⟨23,3,true,(106131/250000)⟩, ⟨19,5,true,(532111/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmmpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmmpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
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
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  exact coordinate_bounds p hbox hs hstate60


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false] ++ base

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-151081654477/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((663845681/250000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((65605756039/2750000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((10124984411/200000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-12882312987/250000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((115572643951/5500000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-1606091861/250000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-100060362847/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((355979928573/11000000000000))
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

def seeds : List Endpoint := [⟨149, false, (32794616957/62500000000)⟩, ⟨145, false, (14044450579/25000000000)⟩, ⟨139, false, (86170704007/125000000000)⟩, ⟨359, false, (149791/200000)⟩, ⟨358, false, (28749859437/55000000000)⟩, ⟨135, false, (21817/25000)⟩, ⟨349, false, (10285838263/12500000000)⟩, ⟨345, false, (13918865997/25000000000)⟩, ⟨289, false, (35051/40000)⟩, ⟨125, false, (82850439487/100000000000)⟩, ⟨249, false, (35051/40000)⟩, ⟨124, false, (35017645701/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (149791/200000)⟩, ⟨123, false, (131191601321/200000000000)⟩, ⟨235, false, (149791/200000)⟩, ⟨49, false, (6709356621/8000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (103737910353/125000000000)⟩, ⟨38, false, (38932877069/68750000000)⟩, ⟨13, false, (8199504927/12500000000)⟩, ⟨35, false, (21817/25000)⟩, ⟨28, false, (148596291887/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (2461608063/25000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (442884441429/1000000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10955549421/25000000000)⟩, ⟨345, true, (3183/25000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (285985332007/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (47649820383/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (57464547413/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (32794616957/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((32794616957/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (14044450579/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((14044450579/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (86170704007/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((86170704007/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (149791/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((149791/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (28749859437/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((28749859437/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (21817/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((21817/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (10285838263/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((10285838263/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (13918865997/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((13918865997/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (35051/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((35051/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (82850439487/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((82850439487/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (35051/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((35051/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (35017645701/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((35017645701/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (149791/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((149791/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (131191601321/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((131191601321/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (149791/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((149791/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (6709356621/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((6709356621/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (103737910353/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((103737910353/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (38932877069/68750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((38932877069/68750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (8199504927/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((8199504927/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (21817/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((21817/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (148596291887/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((148596291887/275000000000))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (2461608063/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-2461608063/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (442884441429/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-442884441429/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (10955549421/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-10955549421/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (3183/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-3183/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (285985332007/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-285985332007/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (47649820383/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-47649820383/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (57464547413/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-57464547413/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(1,[35, 16]), (-1,[13, 56]), (-1,[36, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.supportPent (0,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [58, 53, 38], ⟨245, true, (17779/62500)⟩⟩, ⟨.polynomial 1, [11, 59, 48], ⟨469, false, (27611/40000)⟩⟩, ⟨.polynomial 2, [74, 65, 73, 66, 20], ⟨15, true, (21807/200000)⟩⟩, ⟨.polynomial 3, [80, 53, 78, 58, 14], ⟨29, true, (103363/1000000)⟩⟩, ⟨.polynomial 4, [63, 57, 62, 58, 16], ⟨126, true, (102769/1000000)⟩⟩, ⟨.polynomial 5, [63, 56, 60, 58, 17], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [79, 47, 76, 51, 26], ⟨346, true, (20573/200000)⟩⟩, ⟨.polynomial 7, [79, 48, 77, 49, 27], ⟨356, true, (161183/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (161183/1000000)⟩, ⟨346, true, (20573/200000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (102769/1000000)⟩, ⟨29, true, (103363/1000000)⟩, ⟨15, true, (21807/200000)⟩, ⟨469, false, (27611/40000)⟩, ⟨245, true, (17779/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 43, 63, 44, 20], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 9, [54, 45, 53, 48, 16], ⟨148, true, (29951/250000)⟩⟩, ⟨.polynomial 10, [55, 41, 53, 44, 10], ⟨347, true, (1589/12500)⟩⟩, ⟨.polynomial 11, [82, 44, 74, 56, 13], ⟨14, true, (34407/200000)⟩⟩, ⟨.polynomial 12, [81, 48, 77, 56, 16], ⟨48, true, (3971/40000)⟩⟩, ⟨.polynomial 13, [9, 46, 76, 68, 29], ⟨129, true, (111343/1000000)⟩⟩, ⟨.polynomial 14, [69, 39, 8, 45, 12], ⟨279, true, (11117/100000)⟩⟩, ⟨.polynomial 15, [74, 81, 49, 91, 72, 12, 32], ⟨127, true, (36479/250000)⟩⟩]
def state1 : List Endpoint := [⟨127, true, (36479/250000)⟩, ⟨279, true, (11117/100000)⟩, ⟨129, true, (111343/1000000)⟩, ⟨48, true, (3971/40000)⟩, ⟨14, true, (34407/200000)⟩, ⟨347, true, (1589/12500)⟩, ⟨148, true, (29951/250000)⟩, ⟨489, true, (106073/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 83, 57, 84, 9, 13, 37], ⟨146, true, (91343/500000)⟩⟩, ⟨.polynomial 17, [62, 83, 51, 89, 6, 14, 34], ⟨137, true, (172691/1000000)⟩⟩, ⟨.polynomial 18, [89, 71, 59, 94, 88, 72, 33], ⟨16, true, (131/1250)⟩⟩, ⟨.polynomial 19, [51, 15, 81, 74, 6, 13, 27], ⟨46, true, (49741/500000)⟩⟩, ⟨.polynomial 20, [19, 61, 73, 65, 78, 62, 34], ⟨456, true, (165251/1000000)⟩⟩, ⟨.polynomial 21, [79, 3, 70, 66, 78, 62, 35], ⟨467, true, (126169/1000000)⟩⟩, ⟨.polynomial 22, [55, 83, 8, 15, 77, 63, 33], ⟨369, true, (58223/500000)⟩⟩, ⟨.polynomial 23, [99, 57, 75, 11, 89, 82, 24], ⟨27, true, (153549/1000000)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (153549/1000000)⟩, ⟨369, true, (58223/500000)⟩, ⟨467, true, (126169/1000000)⟩, ⟨456, true, (165251/1000000)⟩, ⟨46, true, (49741/500000)⟩, ⟨16, true, (131/1250)⟩, ⟨137, true, (172691/1000000)⟩, ⟨146, true, (91343/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [91, 58, 52, 12, 90, 7, 25], ⟨67, true, (104909/1000000)⟩⟩, ⟨.polynomial 25, [97, 59, 22, 14, 96, 62, 30], ⟨47, true, (119573/1000000)⟩⟩, ⟨.polynomial 26, [85, 51, 59, 75, 12, 4, 36], ⟨167, true, (96213/1000000)⟩⟩, ⟨.polynomial 27, [101, 7, 85], ⟨24, true, (142741/500000)⟩⟩, ⟨.polynomial 28, [4, 94, 80], ⟨25, true, (339549/1000000)⟩⟩, ⟨.polynomial 29, [99, 9, 22], ⟨34, true, (295347/1000000)⟩⟩, ⟨.polynomial 30, [51, 100, 22], ⟨56, false, (618497/1000000)⟩⟩, ⟨.polynomial 31, [101, 12, 72], ⟨13, true, (727/2500)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (727/2500)⟩, ⟨56, false, (618497/1000000)⟩, ⟨34, true, (295347/1000000)⟩, ⟨25, true, (339549/1000000)⟩, ⟨24, true, (142741/500000)⟩, ⟨167, true, (96213/1000000)⟩, ⟨47, true, (119573/1000000)⟩, ⟨67, true, (104909/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [98, 7, 60], ⟨56, true, (290909/1000000)⟩⟩, ⟨.polynomial 33, [94, 86, 25], ⟨235, true, (347183/1000000)⟩⟩, ⟨.polynomial 34, [95, 29, 75], ⟨123, true, (288769/1000000)⟩⟩, ⟨.polynomial 35, [93, 88, 14], ⟨245, true, (351251/1000000)⟩⟩, ⟨.polynomial 36, [94, 85, 14], ⟨247, true, (312169/1000000)⟩⟩, ⟨.polynomial 37, [89, 22, 63], ⟨259, true, (29717/100000)⟩⟩, ⟨.polynomial 38, [68, 66, 11], ⟨156, true, (282213/1000000)⟩⟩, ⟨.polynomial 39, [66, 8], ⟨59, true, (110319/1000000)⟩⟩]
def state4 : List Endpoint := [⟨59, true, (110319/1000000)⟩, ⟨156, true, (282213/1000000)⟩, ⟨259, true, (29717/100000)⟩, ⟨247, true, (312169/1000000)⟩, ⟨245, true, (351251/1000000)⟩, ⟨123, true, (288769/1000000)⟩, ⟨235, true, (347183/1000000)⟩, ⟨56, true, (290909/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨59, true, (110319/1000000)⟩, ⟨156, true, (282213/1000000)⟩, ⟨259, true, (29717/100000)⟩, ⟨247, true, (312169/1000000)⟩, ⟨245, true, (351251/1000000)⟩, ⟨123, true, (288769/1000000)⟩, ⟨235, true, (347183/1000000)⟩, ⟨56, true, (290909/1000000)⟩, ⟨13, true, (727/2500)⟩, ⟨34, true, (295347/1000000)⟩, ⟨25, true, (339549/1000000)⟩, ⟨24, true, (142741/500000)⟩, ⟨47, true, (119573/1000000)⟩, ⟨27, true, (153549/1000000)⟩, ⟨369, true, (58223/500000)⟩, ⟨46, true, (49741/500000)⟩, ⟨137, true, (172691/1000000)⟩, ⟨127, true, (36479/250000)⟩, ⟨279, true, (11117/100000)⟩, ⟨129, true, (111343/1000000)⟩, ⟨48, true, (3971/40000)⟩, ⟨148, true, (29951/250000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (161183/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (102769/1000000)⟩, ⟨15, true, (21807/200000)⟩, ⟨145, false, (14044450579/25000000000)⟩, ⟨139, false, (86170704007/125000000000)⟩, ⟨359, false, (149791/200000)⟩, ⟨358, false, (28749859437/55000000000)⟩, ⟨135, false, (21817/25000)⟩, ⟨349, false, (10285838263/12500000000)⟩, ⟨289, false, (35051/40000)⟩, ⟨125, false, (82850439487/100000000000)⟩, ⟨249, false, (35051/40000)⟩, ⟨124, false, (35017645701/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (149791/200000)⟩, ⟨123, false, (131191601321/200000000000)⟩, ⟨49, false, (6709356621/8000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (103737910353/125000000000)⟩, ⟨38, false, (38932877069/68750000000)⟩, ⟨13, false, (8199504927/12500000000)⟩, ⟨35, false, (21817/25000)⟩, ⟨28, false, (148596291887/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (442884441429/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10955549421/25000000000)⟩, ⟨345, true, (3183/25000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (47649820383/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 17, 20, 22, 24, 25, 26, 27, 30, 31, 32, 34, 35, 37, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82, 84, 85, 86, 88, 89, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 106, 109, 110, 112, 114, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [6, 37], ⟨234, true, (28253/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [49, 73, 16, 83, 48, 42], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [50, 74, 17, 84, 81, 76, 65], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [50, 71, 81, 16, 51, 40], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [51, 72, 82, 17, 85, 10], ⟨357, true, (140333/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [52, 73, 83, 18, 25, 76, 62], ⟨478, true, (18769/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [52, 72, 82, 88, 18, 9, 0], ⟨467, true, (16981/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [52, 30, 14, 87, 15, 33], ⟨16, true, (54279/500000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (54279/500000)⟩, ⟨467, true, (16981/125000)⟩, ⟨478, true, (18769/200000)⟩, ⟨357, true, (140333/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨234, true, (28253/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [52, 69, 0, 88, 17, 72], ⟨346, true, (104003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [53, 70, 1, 89, 29, 72, 30], ⟨468, true, (97689/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [51, 68, 88, 22, 87, 64, 61], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [50, 72, 36, 86, 15, 76, 70], ⟨456, true, (180573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [51, 73, 37, 87, 30, 72, 1], ⟨679, true, (9913/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [51, 27, 37, 88, 96, 21, 90], ⟨16, true, (25527/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [51, 2, 83, 86, 84, 16], ⟨269, true, (16699/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [52, 3, 84, 87, 50, 71], ⟨469, false, (627527/1000000)⟩⟩]
def state6 : List Endpoint := [⟨469, false, (627527/1000000)⟩, ⟨269, true, (16699/125000)⟩, ⟨16, true, (25527/200000)⟩, ⟨679, true, (9913/100000)⟩, ⟨456, true, (180573/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨468, true, (97689/1000000)⟩, ⟨346, true, (104003/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [53, 4, 85, 88, 50, 43], ⟨156, false, (680887/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [13, 10, 84, 89, 36, 71, 6], ⟨169, true, (34627/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [52, 70, 35, 86, 17, 83, 82], ⟨347, true, (38009/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [51, 72, 79, 0, 24, 92, 38], ⟨127, true, (34533/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [51, 72, 36, 15, 83, 77, 41], ⟨478, true, (9731/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [50, 70, 81, 16, 82, 22, 3], ⟨167, true, (62511/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [49, 74, 77, 80, 33, 32, 105], ⟨27, true, (165679/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [50, 75, 78, 81, 38, 30, 9], ⟨67, true, (16979/125000)⟩⟩]
def state7 : List Endpoint := [⟨67, true, (16979/125000)⟩, ⟨27, true, (165679/1000000)⟩, ⟨167, true, (62511/500000)⟩, ⟨478, true, (9731/100000)⟩, ⟨127, true, (34533/200000)⟩, ⟨347, true, (38009/250000)⟩, ⟨169, true, (34627/250000)⟩, ⟨156, false, (680887/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [51, 76, 79, 82, 15, 47, 85], ⟨367, true, (26527/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [9, 12, 78, 18, 95, 10], ⟨279, true, (129429/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [9, 4, 76, 78, 91, 90, 17], ⟨347, true, (76967/500000)⟩⟩, ⟨.polynomial 41, [108, 68], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 42, [109, 71], ⟨58, true, (194729/500000)⟩⟩, ⟨.polynomial 43, [4, 79], ⟨35, true, (352979/500000)⟩⟩, ⟨.polynomial 44, [97, 17], ⟨249, true, (34949/50000)⟩⟩, ⟨.polynomial 45, [8, 109, 99], ⟨25, true, (351679/1000000)⟩⟩]
def state8 : List Endpoint := [⟨25, true, (351679/1000000)⟩, ⟨249, true, (34949/50000)⟩, ⟨35, true, (352979/500000)⟩, ⟨58, true, (194729/500000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨347, true, (76967/500000)⟩, ⟨279, true, (129429/1000000)⟩, ⟨367, true, (26527/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨25, true, (351679/1000000)⟩, ⟨249, true, (34949/50000)⟩, ⟨35, true, (352979/500000)⟩, ⟨58, true, (194729/500000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨347, true, (76967/500000)⟩, ⟨279, true, (129429/1000000)⟩, ⟨367, true, (26527/250000)⟩, ⟨67, true, (16979/125000)⟩, ⟨167, true, (62511/500000)⟩, ⟨478, true, (9731/100000)⟩, ⟨127, true, (34533/200000)⟩, ⟨156, false, (680887/1000000)⟩, ⟨469, false, (627527/1000000)⟩, ⟨16, true, (25527/200000)⟩, ⟨679, true, (9913/100000)⟩, ⟨456, true, (180573/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨468, true, (97689/1000000)⟩, ⟨467, true, (16981/125000)⟩, ⟨357, true, (140333/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨234, true, (28253/250000)⟩, ⟨59, true, (110319/1000000)⟩, ⟨24, true, (142741/500000)⟩, ⟨129, true, (111343/1000000)⟩, ⟨148, true, (29951/250000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨145, false, (14044450579/25000000000)⟩, ⟨139, false, (86170704007/125000000000)⟩, ⟨359, false, (149791/200000)⟩, ⟨358, false, (28749859437/55000000000)⟩, ⟨135, false, (21817/25000)⟩, ⟨349, false, (10285838263/12500000000)⟩, ⟨289, false, (35051/40000)⟩, ⟨125, false, (82850439487/100000000000)⟩, ⟨124, false, (35017645701/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (149791/200000)⟩, ⟨123, false, (131191601321/200000000000)⟩, ⟨49, false, (6709356621/8000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (103737910353/125000000000)⟩, ⟨38, false, (38932877069/68750000000)⟩, ⟨13, false, (8199504927/12500000000)⟩, ⟨35, false, (21817/25000)⟩, ⟨28, false, (148596291887/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (442884441429/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10955549421/25000000000)⟩, ⟨345, true, (3183/25000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (47649820383/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 16, 18, 19, 20, 21, 22, 25, 27, 28, 29, 30, 31, 32, 43, 51, 53, 54, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109, 110, 112, 114, 115] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [78, 14, 62], ⟨13, true, (62727/200000)⟩⟩, ⟨.polynomial 47, [79, 76, 23], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 48, [79, 10, 54], ⟨56, true, (40229/125000)⟩⟩, ⟨.polynomial 49, [77, 71, 10], ⟨237, true, (73027/250000)⟩⟩, ⟨.polynomial 0, [75, 74, 20], ⟨245, true, (366573/1000000)⟩⟩, ⟨.polynomial 50, [76, 73, 24], ⟨247, true, (40231/125000)⟩⟩, ⟨.polynomial 51, [75, 17, 60], ⟨125, true, (71733/200000)⟩⟩, ⟨.polynomial 52, [76, 13, 58], ⟨259, true, (315429/1000000)⟩⟩]
def state9 : List Endpoint := [⟨259, true, (315429/1000000)⟩, ⟨125, true, (71733/200000)⟩, ⟨247, true, (40231/125000)⟩, ⟨245, true, (366573/1000000)⟩, ⟨237, true, (73027/250000)⟩, ⟨56, true, (40229/125000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨13, true, (62727/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [28, 69, 59], ⟨359, true, (326333/1000000)⟩⟩, ⟨.polynomial 54, [65, 64, 26], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 55, [64, 62, 19], ⟨156, true, (155511/500000)⟩⟩, ⟨.polynomial 2, [13, 87, 10, 36, 55], ⟨15, true, (60401/500000)⟩⟩, ⟨.polynomial 3, [38, 39, 92, 13, 50], ⟨29, true, (110563/1000000)⟩⟩, ⟨.polynomial 4, [85, 83, 84, 6, 52], ⟨126, true, (22513/200000)⟩⟩, ⟨.polynomial 5, [85, 6, 15, 84, 53], ⟨269, true, (34181/250000)⟩⟩, ⟨.polynomial 6, [19, 77, 93, 80, 61], ⟨346, true, (53957/500000)⟩⟩]
def state10 : List Endpoint := [⟨346, true, (53957/500000)⟩, ⟨269, true, (34181/250000)⟩, ⟨126, true, (22513/200000)⟩, ⟨29, true, (110563/1000000)⟩, ⟨15, true, (60401/500000)⟩, ⟨156, true, (155511/500000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨359, true, (326333/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 7, [18, 78, 94, 79, 62], ⟨356, true, (162879/1000000)⟩⟩, ⟨.polynomial 56, [41, 46, 18, 81, 52], ⟨248, true, (46783/500000)⟩⟩, ⟨.polynomial 8, [0, 75, 19, 76, 57], ⟨489, true, (106821/1000000)⟩⟩, ⟨.polynomial 57, [21, 72, 7, 10, 53], ⟨59, true, (24081/200000)⟩⟩, ⟨.polynomial 11, [19, 10, 96, 85, 51], ⟨14, true, (98729/500000)⟩⟩, ⟨.polynomial 12, [19, 79, 24, 85, 54], ⟨48, true, (30847/250000)⟩⟩, ⟨.polynomial 13, [9, 12, 98, 23, 64], ⟨129, true, (23519/200000)⟩⟩, ⟨.polynomial 14, [24, 38, 8, 78, 36], ⟨279, true, (130679/1000000)⟩⟩]
def state11 : List Endpoint := [⟨279, true, (130679/1000000)⟩, ⟨129, true, (23519/200000)⟩, ⟨48, true, (30847/250000)⟩, ⟨14, true, (98729/500000)⟩, ⟨59, true, (24081/200000)⟩, ⟨489, true, (106821/1000000)⟩, ⟨248, true, (46783/500000)⟩, ⟨356, true, (162879/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 19, [42, 11, 99, 25, 2, 9, 60], ⟨46, true, (105761/1000000)⟩⟩, ⟨.polynomial 22, [15, 99, 2, 9, 26, 87, 63], ⟨369, true, (121051/1000000)⟩⟩, ⟨.polynomial 58, [8, 0, 7, 100, 27, 48, 62], ⟨346, true, (59221/500000)⟩⟩, ⟨.polynomial 23, [27, 83, 96, 6, 104, 99, 57], ⟨27, true, (169789/1000000)⟩⟩, ⟨.polynomial 25, [30, 84, 16, 33, 27, 87, 62], ⟨47, true, (32491/250000)⟩⟩, ⟨.polynomial 59, [31, 46, 17, 90, 28, 80, 63], ⟨79, true, (141809/1000000)⟩⟩, ⟨.polynomial 27, [109, 5, 101], ⟨24, true, (291761/1000000)⟩⟩, ⟨.polynomial 28, [3, 108, 100], ⟨25, true, (355789/1000000)⟩⟩]
def state12 : List Endpoint := [⟨25, true, (355789/1000000)⟩, ⟨24, true, (291761/1000000)⟩, ⟨79, true, (141809/1000000)⟩, ⟨47, true, (32491/250000)⟩, ⟨27, true, (169789/1000000)⟩, ⟨346, true, (59221/500000)⟩, ⟨369, true, (121051/1000000)⟩, ⟨46, true, (105761/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 33, [106, 102, 15], ⟨235, true, (348879/1000000)⟩⟩, ⟨.polynomial 34, [107, 19, 95], ⟨123, true, (59713/200000)⟩⟩, ⟨.polynomial 37, [103, 10, 85], ⟨259, true, (316679/1000000)⟩⟩, ⟨.polynomial 60, [31, 56], ⟨234, true, (3041/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [86, 107, 11, 115, 34, 109, 100], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [86, 106, 114, 9, 39, 4], ⟨357, true, (142173/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 105, 113, 117, 9, 32, 48], ⟨467, true, (5663/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [86, 22, 36, 117, 38, 27], ⟨16, true, (128537/1000000)⟩⟩]
def state13 : List Endpoint := [⟨16, true, (128537/1000000)⟩, ⟨467, true, (5663/40000)⟩, ⟨357, true, (142173/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨234, true, (3041/25000)⟩, ⟨259, true, (316679/1000000)⟩, ⟨123, true, (59713/200000)⟩, ⟨235, true, (348879/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨16, true, (128537/1000000)⟩, ⟨467, true, (5663/40000)⟩, ⟨357, true, (142173/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨234, true, (3041/25000)⟩, ⟨259, true, (316679/1000000)⟩, ⟨123, true, (59713/200000)⟩, ⟨25, true, (355789/1000000)⟩, ⟨24, true, (291761/1000000)⟩, ⟨79, true, (141809/1000000)⟩, ⟨47, true, (32491/250000)⟩, ⟨346, true, (59221/500000)⟩, ⟨369, true, (121051/1000000)⟩, ⟨46, true, (105761/1000000)⟩, ⟨129, true, (23519/200000)⟩, ⟨48, true, (30847/250000)⟩, ⟨59, true, (24081/200000)⟩, ⟨489, true, (106821/1000000)⟩, ⟨356, true, (162879/1000000)⟩, ⟨269, true, (34181/250000)⟩, ⟨126, true, (22513/200000)⟩, ⟨15, true, (60401/500000)⟩, ⟨156, true, (155511/500000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨245, true, (366573/1000000)⟩, ⟨56, true, (40229/125000)⟩, ⟨13, true, (62727/200000)⟩, ⟨249, true, (34949/50000)⟩, ⟨35, true, (352979/500000)⟩, ⟨67, true, (16979/125000)⟩, ⟨127, true, (34533/200000)⟩, ⟨156, false, (680887/1000000)⟩, ⟨469, false, (627527/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨148, true, (29951/250000)⟩, ⟨145, false, (14044450579/25000000000)⟩, ⟨139, false, (86170704007/125000000000)⟩, ⟨359, false, (149791/200000)⟩, ⟨358, false, (28749859437/55000000000)⟩, ⟨135, false, (21817/25000)⟩, ⟨349, false, (10285838263/12500000000)⟩, ⟨289, false, (35051/40000)⟩, ⟨125, false, (82850439487/100000000000)⟩, ⟨124, false, (35017645701/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (149791/200000)⟩, ⟨123, false, (131191601321/200000000000)⟩, ⟨49, false, (6709356621/8000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (103737910353/125000000000)⟩, ⟨38, false, (38932877069/68750000000)⟩, ⟨13, false, (8199504927/12500000000)⟩, ⟨35, false, (21817/25000)⟩, ⟨28, false, (148596291887/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (442884441429/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10955549421/25000000000)⟩, ⟨345, true, (3183/25000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (47649820383/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18, 20, 21, 23, 25, 26, 28, 29, 30, 35, 37, 39, 41, 42, 48, 51, 52, 53, 57, 61, 63, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [53, 69, 0, 85, 15, 71, 36], ⟨468, true, (25277/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [54, 70, 1, 86, 10, 69, 34], ⟨679, true, (51737/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [52, 68, 86, 12, 85, 25, 62], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [38, 62, 32, 87, 18, 68, 2], ⟨478, true, (24749/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [52, 73, 24, 85, 28, 77, 71], ⟨456, true, (36549/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [52, 17, 24, 86, 92, 31, 88], ⟨16, true, (133277/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [52, 1, 83, 84, 33, 11], ⟨269, true, (136893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [41, 8, 82, 85, 21, 30, 4], ⟨169, true, (147243/1000000)⟩⟩]
def state14 : List Endpoint := [⟨169, true, (147243/1000000)⟩, ⟨269, true, (136893/1000000)⟩, ⟨16, true, (133277/1000000)⟩, ⟨456, true, (36549/200000)⟩, ⟨478, true, (24749/250000)⟩, ⟨179, true, (15181/125000)⟩, ⟨679, true, (51737/500000)⟩, ⟨468, true, (25277/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [52, 69, 38, 84, 12, 81, 80], ⟨347, true, (3959/25000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [51, 71, 77, 0, 15, 88, 23], ⟨127, true, (178611/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [49, 68, 78, 12, 79, 32, 2], ⟨167, true, (130369/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [48, 72, 74, 77, 24, 36, 5], ⟨67, true, (29217/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [49, 73, 75, 78, 23, 30, 81], ⟨367, true, (108779/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [45, 11, 75, 14, 40, 6], ⟨279, true, (135543/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [45, 3, 73, 75, 87, 86, 25], ⟨347, true, (163819/1000000)⟩⟩, ⟨.polynomial 42, [43, 67], ⟨58, true, (49521/125000)⟩⟩]
def state15 : List Endpoint := [⟨58, true, (49521/125000)⟩, ⟨347, true, (163819/1000000)⟩, ⟨279, true, (135543/1000000)⟩, ⟨367, true, (108779/1000000)⟩, ⟨67, true, (29217/200000)⟩, ⟨167, true, (130369/1000000)⟩, ⟨127, true, (178611/1000000)⟩, ⟨347, true, (3959/25000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 43, [3, 75], ⟨35, true, (708629/1000000)⟩⟩, ⟨.polynomial 44, [92, 15], ⟨249, true, (175831/250000)⟩⟩, ⟨.polynomial 46, [103, 12, 87], ⟨13, true, (319277/1000000)⟩⟩, ⟨.polynomial 47, [104, 101, 22], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 48, [104, 8, 79], ⟨56, true, (66417/200000)⟩⟩, ⟨.polynomial 49, [102, 96, 8], ⟨237, true, (294779/1000000)⟩⟩, ⟨.polynomial 0, [100, 99, 17], ⟨245, true, (73749/200000)⟩⟩, ⟨.polynomial 50, [101, 98, 24], ⟨247, true, (13103/40000)⟩⟩]
def state16 : List Endpoint := [⟨247, true, (13103/40000)⟩, ⟨245, true, (73749/200000)⟩, ⟨237, true, (294779/1000000)⟩, ⟨56, true, (66417/200000)⟩, ⟨38, true, (38431/125000)⟩, ⟨13, true, (319277/1000000)⟩, ⟨249, true, (175831/250000)⟩, ⟨35, true, (708629/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [100, 14, 85], ⟨125, true, (364611/1000000)⟩⟩, ⟨.polynomial 52, [101, 11, 83], ⟨259, true, (321543/1000000)⟩⟩, ⟨.polynomial 53, [28, 94, 84], ⟨359, true, (328173/1000000)⟩⟩, ⟨.polynomial 54, [90, 89, 24], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 55, [89, 87, 17], ⟨156, true, (316369/1000000)⟩⟩, ⟨.polynomial 61, [10, 8, 114, 50, 83], ⟨16, true, (134369/1000000)⟩⟩, ⟨.polynomial 2, [13, 113, 11, 46, 81], ⟨15, true, (125731/1000000)⟩⟩, ⟨.polynomial 3, [39, 45, 118, 13, 76], ⟨29, true, (56953/500000)⟩⟩]
def state17 : List Endpoint := [⟨29, true, (56953/500000)⟩, ⟨15, true, (125731/1000000)⟩, ⟨16, true, (134369/1000000)⟩, ⟨156, true, (316369/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨359, true, (328173/1000000)⟩, ⟨259, true, (321543/1000000)⟩, ⟨125, true, (364611/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨29, true, (56953/500000)⟩, ⟨15, true, (125731/1000000)⟩, ⟨16, true, (134369/1000000)⟩, ⟨156, true, (316369/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨359, true, (328173/1000000)⟩, ⟨259, true, (321543/1000000)⟩, ⟨125, true, (364611/1000000)⟩, ⟨247, true, (13103/40000)⟩, ⟨245, true, (73749/200000)⟩, ⟨237, true, (294779/1000000)⟩, ⟨56, true, (66417/200000)⟩, ⟨38, true, (38431/125000)⟩, ⟨13, true, (319277/1000000)⟩, ⟨249, true, (175831/250000)⟩, ⟨35, true, (708629/1000000)⟩, ⟨58, true, (49521/125000)⟩, ⟨347, true, (163819/1000000)⟩, ⟨67, true, (29217/200000)⟩, ⟨478, true, (24749/250000)⟩, ⟨179, true, (15181/125000)⟩, ⟨679, true, (51737/500000)⟩, ⟨368, true, (15181/125000)⟩, ⟨234, true, (3041/25000)⟩, ⟨25, true, (355789/1000000)⟩, ⟨346, true, (59221/500000)⟩, ⟨489, true, (106821/1000000)⟩, ⟨156, false, (680887/1000000)⟩, ⟨469, false, (627527/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨148, true, (29951/250000)⟩, ⟨145, false, (14044450579/25000000000)⟩, ⟨139, false, (86170704007/125000000000)⟩, ⟨359, false, (149791/200000)⟩, ⟨358, false, (28749859437/55000000000)⟩, ⟨135, false, (21817/25000)⟩, ⟨349, false, (10285838263/12500000000)⟩, ⟨289, false, (35051/40000)⟩, ⟨124, false, (35017645701/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (131191601321/200000000000)⟩, ⟨49, false, (6709356621/8000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (103737910353/125000000000)⟩, ⟨38, false, (38932877069/68750000000)⟩, ⟨13, false, (8199504927/12500000000)⟩, ⟨35, false, (21817/25000)⟩, ⟨28, false, (148596291887/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (442884441429/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10955549421/25000000000)⟩, ⟨345, true, (3183/25000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (47649820383/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 28, 29, 30, 35, 36, 39, 43, 49, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 4, [72, 70, 71, 7, 40], ⟨126, true, (56683/500000)⟩⟩, ⟨.polynomial 5, [72, 7, 15, 71, 41], ⟨269, true, (69067/500000)⟩⟩, ⟨.polynomial 7, [17, 64, 80, 65, 48], ⟨356, true, (163257/1000000)⟩⟩, ⟨.polynomial 56, [26, 29, 17, 67, 40], ⟨248, true, (1191/12500)⟩⟩, ⟨.polynomial 8, [0, 61, 18, 62, 44], ⟨489, true, (107637/1000000)⟩⟩, ⟨.polynomial 57, [20, 58, 6, 10, 41], ⟨59, true, (61399/500000)⟩⟩, ⟨.polynomial 11, [19, 10, 82, 71, 39], ⟨14, true, (25189/125000)⟩⟩, ⟨.polynomial 12, [19, 65, 23, 71, 42], ⟨48, true, (125183/1000000)⟩⟩]
def state18 : List Endpoint := [⟨48, true, (125183/1000000)⟩, ⟨14, true, (25189/125000)⟩, ⟨59, true, (61399/500000)⟩, ⟨489, true, (107637/1000000)⟩, ⟨248, true, (1191/12500)⟩, ⟨356, true, (163257/1000000)⟩, ⟨269, true, (69067/500000)⟩, ⟨126, true, (56683/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 13, [8, 12, 84, 22, 50], ⟨129, true, (29937/250000)⟩⟩, ⟨.polynomial 14, [23, 30, 7, 64, 37], ⟨279, true, (136443/1000000)⟩⟩, ⟨.polynomial 22, [14, 84, 1, 35, 24, 72, 49], ⟨369, true, (123577/1000000)⟩⟩, ⟨.polynomial 58, [7, 0, 6, 85, 25, 33, 49], ⟨346, true, (61169/500000)⟩⟩, ⟨.polynomial 23, [36, 68, 81, 5, 89, 84, 44], ⟨27, true, (171141/1000000)⟩⟩, ⟨.polynomial 25, [28, 69, 14, 30, 26, 72, 49], ⟨47, true, (16643/125000)⟩⟩, ⟨.polynomial 59, [29, 34, 15, 75, 27, 65, 50], ⟨79, true, (146041/1000000)⟩⟩, ⟨.polynomial 28, [2, 92, 84], ⟨25, true, (357141/1000000)⟩⟩]
def state19 : List Endpoint := [⟨25, true, (357141/1000000)⟩, ⟨79, true, (146041/1000000)⟩, ⟨47, true, (16643/125000)⟩, ⟨27, true, (171141/1000000)⟩, ⟨346, true, (61169/500000)⟩, ⟨369, true, (123577/1000000)⟩, ⟨279, true, (136443/1000000)⟩, ⟨129, true, (29937/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 31, [94, 18, 78], ⟨13, true, (320369/1000000)⟩⟩, ⟨.polynomial 33, [91, 87, 14], ⟨235, true, (349257/1000000)⟩⟩, ⟨.polynomial 34, [92, 17, 80], ⟨123, true, (149683/500000)⟩⟩, ⟨.polynomial 37, [88, 9, 70], ⟨259, true, (322443/1000000)⟩⟩, ⟨.polynomial 62, [31, 63], ⟨46, true, (54049/500000)⟩⟩, ⟨.polynomial 60, [31, 50], ⟨234, true, (1918/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [72, 93, 1, 101, 34, 95, 86], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [72, 92, 100, 10, 38, 5], ⟨357, true, (17823/125000)⟩⟩]
def state20 : List Endpoint := [⟨357, true, (17823/125000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨234, true, (1918/15625)⟩, ⟨46, true, (54049/500000)⟩, ⟨259, true, (322443/1000000)⟩, ⟨123, true, (149683/500000)⟩, ⟨235, true, (349257/1000000)⟩, ⟨13, true, (320369/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [72, 91, 99, 103, 10, 32, 43], ⟨467, true, (72107/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [72, 22, 36, 103, 8, 26], ⟨16, true, (13531/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [72, 88, 0, 104, 18, 90, 57], ⟨468, true, (50681/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [73, 89, 1, 105, 12, 88, 47], ⟨679, true, (104553/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [71, 87, 105, 14, 104, 32, 81], ⟨179, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [59, 81, 47, 106, 21, 87, 2], ⟨478, true, (24829/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [71, 92, 29, 104, 39, 96, 90], ⟨456, true, (183053/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [71, 0, 101, 102, 45, 11], ⟨269, true, (27651/200000)⟩⟩]
def state21 : List Endpoint := [⟨269, true, (27651/200000)⟩, ⟨456, true, (183053/1000000)⟩, ⟨478, true, (24829/250000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨679, true, (104553/1000000)⟩, ⟨468, true, (50681/500000)⟩, ⟨16, true, (13531/100000)⟩, ⟨467, true, (72107/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨269, true, (27651/200000)⟩, ⟨456, true, (183053/1000000)⟩, ⟨478, true, (24829/250000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨679, true, (104553/1000000)⟩, ⟨16, true, (13531/100000)⟩, ⟨467, true, (72107/500000)⟩, ⟨357, true, (17823/125000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨234, true, (1918/15625)⟩, ⟨46, true, (54049/500000)⟩, ⟨123, true, (149683/500000)⟩, ⟨25, true, (357141/1000000)⟩, ⟨346, true, (61169/500000)⟩, ⟨129, true, (29937/250000)⟩, ⟨59, true, (61399/500000)⟩, ⟨489, true, (107637/1000000)⟩, ⟨356, true, (163257/1000000)⟩, ⟨15, true, (125731/1000000)⟩, ⟨156, true, (316369/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨56, true, (66417/200000)⟩, ⟨249, true, (175831/250000)⟩, ⟨35, true, (708629/1000000)⟩, ⟨347, true, (163819/1000000)⟩, ⟨156, false, (680887/1000000)⟩, ⟨469, false, (627527/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨148, true, (29951/250000)⟩, ⟨145, false, (14044450579/25000000000)⟩, ⟨139, false, (86170704007/125000000000)⟩, ⟨359, false, (149791/200000)⟩, ⟨358, false, (28749859437/55000000000)⟩, ⟨135, false, (21817/25000)⟩, ⟨349, false, (10285838263/12500000000)⟩, ⟨289, false, (35051/40000)⟩, ⟨124, false, (35017645701/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (131191601321/200000000000)⟩, ⟨49, false, (6709356621/8000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (103737910353/125000000000)⟩, ⟨38, false, (38932877069/68750000000)⟩, ⟨13, false, (8199504927/12500000000)⟩, ⟨35, false, (21817/25000)⟩, ⟨28, false, (148596291887/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (442884441429/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10955549421/25000000000)⟩, ⟨345, true, (3183/25000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (47649820383/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 16, 20, 23, 26, 27, 29, 33, 35, 36, 43, 46, 47, 49, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [27, 6, 66, 69, 14, 20, 3], ⟨169, true, (149323/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [36, 54, 60, 25, 12, 71, 15], ⟨127, true, (11273/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [34, 51, 61, 9, 62, 21, 1], ⟨167, true, (131459/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [33, 55, 57, 60, 13, 24, 8], ⟨67, true, (74841/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [34, 56, 58, 61, 17, 21, 64], ⟨367, true, (109487/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [31, 9, 58, 11, 27, 5], ⟨279, true, (137671/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [31, 3, 56, 58, 70, 69, 19], ⟨347, true, (33289/200000)⟩⟩, ⟨.polynomial 42, [30, 50], ⟨58, true, (397667/1000000)⟩⟩]
def state22 : List Endpoint := [⟨58, true, (397667/1000000)⟩, ⟨347, true, (33289/200000)⟩, ⟨279, true, (137671/1000000)⟩, ⟨367, true, (109487/1000000)⟩, ⟨67, true, (74841/500000)⟩, ⟨167, true, (131459/1000000)⟩, ⟨127, true, (11273/62500)⟩, ⟨169, true, (149323/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 43, [3, 58], ⟨35, true, (709337/1000000)⟩⟩, ⟨.polynomial 44, [75, 13], ⟨249, true, (704403/1000000)⟩⟩, ⟨.polynomial 63, [87, 20, 79], ⟨24, true, (147049/500000)⟩⟩, ⟨.polynomial 46, [87, 16, 71], ⟨13, true, (32131/100000)⟩⟩, ⟨.polynomial 47, [88, 85, 20], ⟨38, true, (307903/1000000)⟩⟩, ⟨.polynomial 48, [88, 9, 63], ⟨56, true, (167841/500000)⟩⟩, ⟨.polynomial 49, [86, 80, 9], ⟨237, true, (295487/1000000)⟩⟩, ⟨.polynomial 0, [84, 83, 16], ⟨245, true, (369053/1000000)⟩⟩]
def state23 : List Endpoint := [⟨245, true, (369053/1000000)⟩, ⟨237, true, (295487/1000000)⟩, ⟨56, true, (167841/500000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨13, true, (32131/100000)⟩, ⟨24, true, (147049/500000)⟩, ⟨249, true, (704403/1000000)⟩, ⟨35, true, (709337/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 50, [85, 82, 22], ⟨247, true, (165107/500000)⟩⟩, ⟨.polynomial 51, [84, 15, 69], ⟨125, true, (11449/31250)⟩⟩, ⟨.polynomial 52, [85, 12, 67], ⟨259, true, (323671/1000000)⟩⟩, ⟨.polynomial 53, [26, 78, 68], ⟨359, true, (41073/125000)⟩⟩, ⟨.polynomial 54, [74, 73, 23], ⟨149, true, (307903/1000000)⟩⟩, ⟨.polynomial 55, [73, 71, 18], ⟨156, true, (317459/1000000)⟩⟩, ⟨.polynomial 61, [10, 8, 98, 40, 67], ⟨16, true, (4281/31250)⟩⟩, ⟨.polynomial 2, [14, 97, 11, 38, 65], ⟨15, true, (15879/125000)⟩⟩]
def state24 : List Endpoint := [⟨15, true, (15879/125000)⟩, ⟨16, true, (4281/31250)⟩, ⟨156, true, (317459/1000000)⟩, ⟨149, true, (307903/1000000)⟩, ⟨359, true, (41073/125000)⟩, ⟨259, true, (323671/1000000)⟩, ⟨125, true, (11449/31250)⟩, ⟨247, true, (165107/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 3, [13, 38, 102, 14, 61], ⟨29, true, (57529/500000)⟩⟩, ⟨.polynomial 4, [95, 93, 94, 7, 63], ⟨126, true, (113603/1000000)⟩⟩, ⟨.polynomial 5, [95, 7, 16, 94, 64], ⟨269, true, (69283/500000)⟩⟩, ⟨.polynomial 7, [18, 87, 103, 88, 71], ⟨356, true, (81679/500000)⟩⟩, ⟨.polynomial 56, [37, 44, 18, 90, 63], ⟨248, true, (23917/250000)⟩⟩, ⟨.polynomial 8, [0, 84, 19, 85, 67], ⟨489, true, (21567/200000)⟩⟩, ⟨.polynomial 57, [21, 81, 6, 10, 64], ⟨59, true, (123423/1000000)⟩⟩, ⟨.polynomial 11, [19, 10, 105, 94, 62], ⟨14, true, (202631/1000000)⟩⟩]
def state25 : List Endpoint := [⟨14, true, (202631/1000000)⟩, ⟨59, true, (123423/1000000)⟩, ⟨489, true, (21567/200000)⟩, ⟨248, true, (23917/250000)⟩, ⟨356, true, (81679/500000)⟩, ⟨269, true, (69283/500000)⟩, ⟨126, true, (113603/1000000)⟩, ⟨29, true, (57529/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 12, [19, 88, 24, 94, 65], ⟨48, true, (12553/100000)⟩⟩, ⟨.polynomial 13, [8, 12, 107, 23, 73], ⟨129, true, (3761/31250)⟩⟩, ⟨.polynomial 14, [24, 38, 7, 87, 60], ⟨279, true, (17237/125000)⟩⟩, ⟨.polynomial 22, [14, 107, 1, 48, 25, 95, 72], ⟨369, true, (124357/1000000)⟩⟩, ⟨.polynomial 58, [7, 0, 6, 108, 26, 44, 72], ⟨346, true, (61507/500000)⟩⟩, ⟨.polynomial 23, [49, 91, 104, 5, 112, 107, 67], ⟨27, true, (3431/20000)⟩⟩, ⟨.polynomial 25, [29, 92, 14, 31, 26, 95, 72], ⟨47, true, (67031/500000)⟩⟩, ⟨.polynomial 59, [30, 42, 15, 98, 27, 88, 73], ⟨79, true, (9179/62500)⟩⟩]
def state26 : List Endpoint := [⟨79, true, (9179/62500)⟩, ⟨47, true, (67031/500000)⟩, ⟨27, true, (3431/20000)⟩, ⟨346, true, (61507/500000)⟩, ⟨369, true, (124357/1000000)⟩, ⟨279, true, (17237/125000)⟩, ⟨129, true, (3761/31250)⟩, ⟨48, true, (12553/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨79, true, (9179/62500)⟩, ⟨47, true, (67031/500000)⟩, ⟨27, true, (3431/20000)⟩, ⟨346, true, (61507/500000)⟩, ⟨279, true, (17237/125000)⟩, ⟨129, true, (3761/31250)⟩, ⟨48, true, (12553/100000)⟩, ⟨59, true, (123423/1000000)⟩, ⟨489, true, (21567/200000)⟩, ⟨356, true, (81679/500000)⟩, ⟨126, true, (113603/1000000)⟩, ⟨15, true, (15879/125000)⟩, ⟨16, true, (4281/31250)⟩, ⟨156, true, (317459/1000000)⟩, ⟨149, true, (307903/1000000)⟩, ⟨247, true, (165107/500000)⟩, ⟨245, true, (369053/1000000)⟩, ⟨237, true, (295487/1000000)⟩, ⟨56, true, (167841/500000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨249, true, (704403/1000000)⟩, ⟨35, true, (709337/1000000)⟩, ⟨347, true, (33289/200000)⟩, ⟨67, true, (74841/500000)⟩, ⟨478, true, (24829/250000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨156, false, (680887/1000000)⟩, ⟨469, false, (627527/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨148, true, (29951/250000)⟩, ⟨145, false, (14044450579/25000000000)⟩, ⟨139, false, (86170704007/125000000000)⟩, ⟨359, false, (149791/200000)⟩, ⟨358, false, (28749859437/55000000000)⟩, ⟨135, false, (21817/25000)⟩, ⟨349, false, (10285838263/12500000000)⟩, ⟨289, false, (35051/40000)⟩, ⟨124, false, (35017645701/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (131191601321/200000000000)⟩, ⟨49, false, (6709356621/8000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (103737910353/125000000000)⟩, ⟨38, false, (38932877069/68750000000)⟩, ⟨13, false, (8199504927/12500000000)⟩, ⟨35, false, (21817/25000)⟩, ⟨28, false, (148596291887/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (442884441429/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10955549421/25000000000)⟩, ⟨345, true, (3183/25000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (47649820383/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 5, 6, 7, 9, 10, 12, 14, 16, 17, 18, 19, 23, 24, 25, 26, 27, 30, 31, 33, 36, 42, 43, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 28, [2, 76, 68], ⟨25, true, (7151/20000)⟩⟩, ⟨.polynomial 31, [78, 13, 62], ⟨13, true, (20187/62500)⟩⟩, ⟨.polynomial 33, [75, 71, 11], ⟨235, true, (174679/500000)⟩⟩, ⟨.polynomial 34, [76, 13, 64], ⟨123, true, (299603/1000000)⟩⟩, ⟨.polynomial 37, [72, 8, 54], ⟨259, true, (40487/125000)⟩⟩, ⟨.polynomial 62, [23, 47], ⟨46, true, (27317/250000)⟩⟩, ⟨.polynomial 60, [23, 34], ⟨234, true, (123047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [56, 77, 1, 85, 26, 79, 70], ⟨368, true, (24393/200000)⟩⟩]
def state27 : List Endpoint := [⟨368, true, (24393/200000)⟩, ⟨234, true, (123047/1000000)⟩, ⟨46, true, (27317/250000)⟩, ⟨259, true, (40487/125000)⟩, ⟨123, true, (299603/1000000)⟩, ⟨235, true, (174679/500000)⟩, ⟨13, true, (20187/62500)⟩, ⟨25, true, (7151/20000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [56, 76, 84, 10, 29, 5], ⟨357, true, (142693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [56, 75, 83, 87, 10, 24, 33], ⟨467, true, (36259/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [56, 19, 28, 87, 8, 21], ⟨16, true, (68889/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [56, 72, 0, 88, 17, 74, 41], ⟨468, true, (25353/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [57, 73, 1, 89, 12, 72, 37], ⟨679, true, (52367/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [55, 71, 89, 14, 88, 27, 65], ⟨179, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [43, 65, 37, 90, 20, 71, 2], ⟨478, true, (99377/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [55, 76, 25, 88, 31, 80, 74], ⟨456, true, (183097/1000000)⟩⟩]
def state28 : List Endpoint := [⟨456, true, (183097/1000000)⟩, ⟨478, true, (99377/1000000)⟩, ⟨179, true, (24393/200000)⟩, ⟨679, true, (52367/500000)⟩, ⟨468, true, (25353/250000)⟩, ⟨16, true, (68889/500000)⟩, ⟨467, true, (36259/250000)⟩, ⟨357, true, (142693/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [55, 0, 85, 86, 36, 11], ⟨269, true, (34649/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [45, 7, 84, 87, 22, 31, 3], ⟨169, true, (149819/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [54, 72, 78, 40, 14, 89, 23], ⟨127, true, (90431/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [52, 69, 79, 10, 80, 32, 1], ⟨167, true, (131697/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [51, 73, 75, 78, 14, 38, 9], ⟨67, true, (151469/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [52, 74, 76, 79, 24, 30, 82], ⟨367, true, (6851/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [49, 9, 76, 12, 42, 5], ⟨279, true, (17263/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [49, 3, 74, 76, 88, 87, 26], ⟨347, true, (1669/10000)⟩⟩]
def state29 : List Endpoint := [⟨347, true, (1669/10000)⟩, ⟨279, true, (17263/125000)⟩, ⟨367, true, (6851/62500)⟩, ⟨67, true, (151469/1000000)⟩, ⟨167, true, (131697/1000000)⟩, ⟨127, true, (90431/500000)⟩, ⟨169, true, (149819/1000000)⟩, ⟨269, true, (34649/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 42, [45, 68], ⟨58, true, (79613/200000)⟩⟩, ⟨.polynomial 43, [3, 76], ⟨35, true, (354733/500000)⟩⟩, ⟨.polynomial 44, [93, 13], ⟨249, true, (88073/125000)⟩⟩, ⟨.polynomial 63, [105, 21, 97], ⟨24, true, (73817/250000)⟩⟩, ⟨.polynomial 46, [105, 17, 89], ⟨13, true, (161889/500000)⟩⟩, ⟨.polynomial 47, [106, 103, 21], ⟨38, true, (61593/200000)⟩⟩, ⟨.polynomial 48, [106, 9, 81], ⟨56, true, (337469/1000000)⟩⟩, ⟨.polynomial 49, [104, 98, 9], ⟨237, true, (4619/15625)⟩⟩]
def state30 : List Endpoint := [⟨237, true, (4619/15625)⟩, ⟨56, true, (337469/1000000)⟩, ⟨38, true, (61593/200000)⟩, ⟨13, true, (161889/500000)⟩, ⟨24, true, (73817/250000)⟩, ⟨249, true, (88073/125000)⟩, ⟨35, true, (354733/500000)⟩, ⟨58, true, (79613/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 0, [102, 101, 16], ⟨245, true, (369097/1000000)⟩⟩, ⟨.polynomial 50, [103, 100, 23], ⟨247, true, (82759/250000)⟩⟩, ⟨.polynomial 51, [102, 15, 87], ⟨125, true, (183431/500000)⟩⟩, ⟨.polynomial 52, [103, 12, 85], ⟨259, true, (40513/125000)⟩⟩, ⟨.polynomial 53, [27, 96, 86], ⟨359, true, (328693/1000000)⟩⟩, ⟨.polynomial 54, [92, 91, 23], ⟨149, true, (61593/200000)⟩⟩, ⟨.polynomial 55, [91, 89, 18], ⟨156, true, (317697/1000000)⟩⟩, ⟨.polynomial 61, [10, 8, 116, 50, 85], ⟨16, true, (138743/1000000)⟩⟩]
def state31 : List Endpoint := [⟨16, true, (138743/1000000)⟩, ⟨156, true, (317697/1000000)⟩, ⟨149, true, (61593/200000)⟩, ⟨359, true, (328693/1000000)⟩, ⟨259, true, (40513/125000)⟩, ⟨125, true, (183431/500000)⟩, ⟨247, true, (82759/250000)⟩, ⟨245, true, (369097/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨16, true, (138743/1000000)⟩, ⟨156, true, (317697/1000000)⟩, ⟨149, true, (61593/200000)⟩, ⟨359, true, (328693/1000000)⟩, ⟨259, true, (40513/125000)⟩, ⟨125, true, (183431/500000)⟩, ⟨247, true, (82759/250000)⟩, ⟨245, true, (369097/1000000)⟩, ⟨237, true, (4619/15625)⟩, ⟨56, true, (337469/1000000)⟩, ⟨38, true, (61593/200000)⟩, ⟨13, true, (161889/500000)⟩, ⟨24, true, (73817/250000)⟩, ⟨249, true, (88073/125000)⟩, ⟨35, true, (354733/500000)⟩, ⟨58, true, (79613/200000)⟩, ⟨347, true, (1669/10000)⟩, ⟨67, true, (151469/1000000)⟩, ⟨478, true, (99377/1000000)⟩, ⟨179, true, (24393/200000)⟩, ⟨679, true, (52367/500000)⟩, ⟨368, true, (24393/200000)⟩, ⟨234, true, (123047/1000000)⟩, ⟨25, true, (7151/20000)⟩, ⟨346, true, (61507/500000)⟩, ⟨129, true, (3761/31250)⟩, ⟨59, true, (123423/1000000)⟩, ⟨489, true, (21567/200000)⟩, ⟨156, false, (680887/1000000)⟩, ⟨469, false, (627527/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨148, true, (29951/250000)⟩, ⟨145, false, (14044450579/25000000000)⟩, ⟨139, false, (86170704007/125000000000)⟩, ⟨359, false, (149791/200000)⟩, ⟨358, false, (28749859437/55000000000)⟩, ⟨135, false, (21817/25000)⟩, ⟨349, false, (10285838263/12500000000)⟩, ⟨289, false, (35051/40000)⟩, ⟨124, false, (35017645701/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (131191601321/200000000000)⟩, ⟨49, false, (6709356621/8000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (103737910353/125000000000)⟩, ⟨38, false, (38932877069/68750000000)⟩, ⟨13, false, (8199504927/12500000000)⟩, ⟨35, false, (21817/25000)⟩, ⟨28, false, (148596291887/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (442884441429/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10955549421/25000000000)⟩, ⟨345, true, (3183/25000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (47649820383/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 25, 26, 27, 32, 33, 39, 43, 45, 47, 48, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 2, [14, 77, 11, 26, 45], ⟨15, true, (25531/200000)⟩⟩, ⟨.polynomial 3, [13, 26, 82, 14, 41], ⟨29, true, (115441/1000000)⟩⟩, ⟨.polynomial 4, [75, 73, 74, 7, 43], ⟨126, true, (11367/100000)⟩⟩, ⟨.polynomial 5, [75, 7, 16, 74, 44], ⟨269, true, (138649/1000000)⟩⟩, ⟨.polynomial 7, [18, 67, 83, 68, 51], ⟨356, true, (10211/62500)⟩⟩, ⟨.polynomial 56, [27, 32, 18, 70, 43], ⟨248, true, (23939/250000)⟩⟩, ⟨.polynomial 8, [0, 64, 19, 65, 47], ⟨489, true, (107871/1000000)⟩⟩, ⟨.polynomial 57, [21, 61, 6, 10, 44], ⟨59, true, (123687/1000000)⟩⟩]
def state32 : List Endpoint := [⟨59, true, (123687/1000000)⟩, ⟨489, true, (107871/1000000)⟩, ⟨248, true, (23939/250000)⟩, ⟨356, true, (10211/62500)⟩, ⟨269, true, (138649/1000000)⟩, ⟨126, true, (11367/100000)⟩, ⟨29, true, (115441/1000000)⟩, ⟨15, true, (25531/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 11, [19, 10, 85, 74, 42], ⟨14, true, (101881/500000)⟩⟩, ⟨.polynomial 12, [19, 68, 24, 74, 45], ⟨48, true, (31403/250000)⟩⟩, ⟨.polynomial 13, [8, 12, 87, 23, 53], ⟨129, true, (120521/1000000)⟩⟩, ⟨.polynomial 14, [24, 31, 7, 67, 40], ⟨279, true, (69071/500000)⟩⟩, ⟨.polynomial 22, [14, 87, 1, 36, 25, 75, 52], ⟨369, true, (249/2000)⟩⟩, ⟨.polynomial 58, [7, 0, 6, 88, 26, 34, 52], ⟨346, true, (123121/1000000)⟩⟩, ⟨.polynomial 23, [37, 71, 84, 5, 92, 87, 47], ⟨27, true, (34361/200000)⟩⟩, ⟨.polynomial 25, [29, 72, 14, 31, 26, 75, 52], ⟨47, true, (5381/40000)⟩⟩]
def state33 : List Endpoint := [⟨47, true, (5381/40000)⟩, ⟨27, true, (34361/200000)⟩, ⟨346, true, (123121/1000000)⟩, ⟨369, true, (249/2000)⟩, ⟨279, true, (69071/500000)⟩, ⟨129, true, (120521/1000000)⟩, ⟨48, true, (31403/250000)⟩, ⟨14, true, (101881/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 59, [30, 35, 15, 78, 27, 68, 53], ⟨79, true, (73631/500000)⟩⟩, ⟨.polynomial 28, [2, 95, 87], ⟨25, true, (71561/200000)⟩⟩, ⟨.polynomial 31, [97, 18, 81], ⟨13, true, (324743/1000000)⟩⟩, ⟨.polynomial 33, [94, 90, 14], ⟨235, true, (5459/15625)⟩⟩, ⟨.polynomial 34, [95, 17, 83], ⟨123, true, (29967/100000)⟩⟩, ⟨.polynomial 37, [91, 9, 73], ⟨259, true, (162071/500000)⟩⟩, ⟨.polynomial 62, [31, 66], ⟨46, true, (2197/20000)⟩⟩, ⟨.polynomial 60, [31, 53], ⟨234, true, (123101/1000000)⟩⟩]
def state34 : List Endpoint := [⟨234, true, (123101/1000000)⟩, ⟨46, true, (2197/20000)⟩, ⟨259, true, (162071/500000)⟩, ⟨123, true, (29967/100000)⟩, ⟨235, true, (5459/15625)⟩, ⟨13, true, (324743/1000000)⟩, ⟨25, true, (71561/200000)⟩, ⟨79, true, (73631/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [75, 96, 1, 104, 34, 98, 89], ⟨368, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [75, 95, 103, 10, 39, 5], ⟨357, true, (142713/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [75, 94, 102, 106, 10, 32, 44], ⟨467, true, (145297/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [75, 22, 36, 106, 8, 26], ⟨16, true, (139183/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [75, 91, 0, 107, 18, 93, 60], ⟨468, true, (101423/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [76, 92, 1, 108, 12, 91, 48], ⟨679, true, (104799/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [74, 90, 108, 14, 107, 32, 84], ⟨179, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [62, 84, 48, 109, 21, 90, 2], ⟨478, true, (1553/15625)⟩⟩]
def state35 : List Endpoint := [⟨478, true, (1553/15625)⟩, ⟨179, true, (121973/1000000)⟩, ⟨679, true, (104799/1000000)⟩, ⟨468, true, (101423/1000000)⟩, ⟨16, true, (139183/1000000)⟩, ⟨467, true, (145297/1000000)⟩, ⟨357, true, (142713/1000000)⟩, ⟨368, true, (121973/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨478, true, (1553/15625)⟩, ⟨179, true, (121973/1000000)⟩, ⟨679, true, (104799/1000000)⟩, ⟨16, true, (139183/1000000)⟩, ⟨467, true, (145297/1000000)⟩, ⟨357, true, (142713/1000000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨234, true, (123101/1000000)⟩, ⟨46, true, (2197/20000)⟩, ⟨259, true, (162071/500000)⟩, ⟨123, true, (29967/100000)⟩, ⟨235, true, (5459/15625)⟩, ⟨25, true, (71561/200000)⟩, ⟨346, true, (123121/1000000)⟩, ⟨129, true, (120521/1000000)⟩, ⟨59, true, (123687/1000000)⟩, ⟨489, true, (107871/1000000)⟩, ⟨356, true, (10211/62500)⟩, ⟨126, true, (11367/100000)⟩, ⟨15, true, (25531/200000)⟩, ⟨156, true, (317697/1000000)⟩, ⟨149, true, (61593/200000)⟩, ⟨245, true, (369097/1000000)⟩, ⟨56, true, (337469/1000000)⟩, ⟨249, true, (88073/125000)⟩, ⟨35, true, (354733/500000)⟩, ⟨347, true, (1669/10000)⟩, ⟨156, false, (680887/1000000)⟩, ⟨469, false, (627527/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨148, true, (29951/250000)⟩, ⟨145, false, (14044450579/25000000000)⟩, ⟨139, false, (86170704007/125000000000)⟩, ⟨359, false, (149791/200000)⟩, ⟨358, false, (28749859437/55000000000)⟩, ⟨135, false, (21817/25000)⟩, ⟨349, false, (10285838263/12500000000)⟩, ⟨289, false, (35051/40000)⟩, ⟨124, false, (35017645701/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (131191601321/200000000000)⟩, ⟨49, false, (6709356621/8000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (103737910353/125000000000)⟩, ⟨38, false, (38932877069/68750000000)⟩, ⟨13, false, (8199504927/12500000000)⟩, ⟨35, false, (21817/25000)⟩, ⟨28, false, (148596291887/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (442884441429/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10955549421/25000000000)⟩, ⟨345, true, (3183/25000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (47649820383/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 18, 21, 24, 25, 27, 29, 31, 33, 34, 39, 41, 45, 46, 48, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [41, 62, 18, 74, 22, 66, 60], ⟨456, true, (183103/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [41, 0, 71, 72, 25, 10], ⟨269, true, (69327/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [31, 6, 70, 73, 16, 23, 3], ⟨169, true, (149947/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [40, 58, 64, 29, 13, 75, 17], ⟨127, true, (181/1000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [38, 55, 65, 9, 66, 24, 1], ⟨167, true, (16469/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [37, 59, 61, 64, 13, 28, 8], ⟨67, true, (152387/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [38, 60, 62, 65, 19, 23, 68], ⟨367, true, (27409/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [35, 9, 62, 11, 31, 5], ⟨279, true, (17277/125000)⟩⟩]
def state36 : List Endpoint := [⟨279, true, (17277/125000)⟩, ⟨367, true, (27409/250000)⟩, ⟨67, true, (152387/1000000)⟩, ⟨167, true, (16469/125000)⟩, ⟨127, true, (181/1000)⟩, ⟨169, true, (149947/1000000)⟩, ⟨269, true, (69327/500000)⟩, ⟨456, true, (183103/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [35, 3, 60, 62, 74, 73, 21], ⟨347, true, (41743/250000)⟩⟩, ⟨.polynomial 42, [34, 54], ⟨58, true, (398137/1000000)⟩⟩, ⟨.polynomial 43, [3, 62], ⟨35, true, (354743/500000)⟩⟩, ⟨.polynomial 44, [79, 13], ⟨249, true, (704649/1000000)⟩⟩, ⟨.polynomial 63, [91, 20, 83], ⟨24, true, (5917/20000)⟩⟩, ⟨.polynomial 46, [91, 16, 75], ⟨13, true, (325183/1000000)⟩⟩, ⟨.polynomial 47, [92, 89, 20], ⟨38, true, (307973/1000000)⟩⟩, ⟨.polynomial 48, [92, 9, 67], ⟨56, true, (338387/1000000)⟩⟩]
def state37 : List Endpoint := [⟨56, true, (338387/1000000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨13, true, (325183/1000000)⟩, ⟨24, true, (5917/20000)⟩, ⟨249, true, (704649/1000000)⟩, ⟨35, true, (354743/500000)⟩, ⟨58, true, (398137/1000000)⟩, ⟨347, true, (41743/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 49, [90, 84, 9], ⟨237, true, (73909/250000)⟩⟩, ⟨.polynomial 0, [88, 87, 16], ⟨245, true, (369103/1000000)⟩⟩, ⟨.polynomial 50, [89, 86, 22], ⟨247, true, (331297/1000000)⟩⟩, ⟨.polynomial 51, [88, 15, 73], ⟨125, true, (367/1000)⟩⟩, ⟨.polynomial 52, [89, 12, 71], ⟨259, true, (40527/125000)⟩⟩, ⟨.polynomial 53, [26, 82, 72], ⟨359, true, (328713/1000000)⟩⟩, ⟨.polynomial 54, [78, 77, 23], ⟨149, true, (307973/1000000)⟩⟩, ⟨.polynomial 55, [77, 75, 18], ⟨156, true, (39719/125000)⟩⟩]
def state38 : List Endpoint := [⟨156, true, (39719/125000)⟩, ⟨149, true, (307973/1000000)⟩, ⟨359, true, (328713/1000000)⟩, ⟨259, true, (40527/125000)⟩, ⟨125, true, (367/1000)⟩, ⟨247, true, (331297/1000000)⟩, ⟨245, true, (369103/1000000)⟩, ⟨237, true, (73909/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 61, [10, 8, 102, 43, 71], ⟨16, true, (27939/200000)⟩⟩, ⟨.polynomial 2, [14, 101, 11, 40, 69], ⟨15, true, (12797/100000)⟩⟩, ⟨.polynomial 3, [13, 40, 106, 14, 65], ⟨29, true, (23117/200000)⟩⟩, ⟨.polynomial 4, [99, 97, 98, 7, 67], ⟨126, true, (14211/125000)⟩⟩, ⟨.polynomial 5, [99, 7, 16, 98, 68], ⟨269, true, (138673/1000000)⟩⟩, ⟨.polynomial 7, [18, 91, 107, 92, 75], ⟨356, true, (163379/1000000)⟩⟩, ⟨.polynomial 56, [37, 46, 18, 94, 67], ⟨248, true, (2993/31250)⟩⟩, ⟨.polynomial 8, [0, 88, 19, 89, 71], ⟨489, true, (107883/1000000)⟩⟩]
def state39 : List Endpoint := [⟨489, true, (107883/1000000)⟩, ⟨248, true, (2993/31250)⟩, ⟨356, true, (163379/1000000)⟩, ⟨269, true, (138673/1000000)⟩, ⟨126, true, (14211/125000)⟩, ⟨29, true, (23117/200000)⟩, ⟨15, true, (12797/100000)⟩, ⟨16, true, (27939/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 64, [21, 101, 109, 43, 81], ⟨357, true, (35679/250000)⟩⟩, ⟨.polynomial 57, [22, 86, 7, 11, 69], ⟨59, true, (123811/1000000)⟩⟩, ⟨.polynomial 11, [20, 11, 110, 99, 67], ⟨14, true, (102197/500000)⟩⟩, ⟨.polynomial 12, [20, 93, 25, 99, 70], ⟨48, true, (62813/500000)⟩⟩, ⟨.polynomial 13, [9, 13, 112, 24, 78], ⟨129, true, (120583/1000000)⟩⟩, ⟨.polynomial 14, [25, 39, 8, 92, 65], ⟨279, true, (13823/100000)⟩⟩, ⟨.polynomial 22, [15, 112, 1, 51, 26, 100, 77], ⟨369, true, (124531/1000000)⟩⟩, ⟨.polynomial 58, [8, 0, 7, 113, 27, 45, 77], ⟨346, true, (15393/125000)⟩⟩]
def state40 : List Endpoint := [⟨346, true, (15393/125000)⟩, ⟨369, true, (124531/1000000)⟩, ⟨279, true, (13823/100000)⟩, ⟨129, true, (120583/1000000)⟩, ⟨48, true, (62813/500000)⟩, ⟨14, true, (102197/500000)⟩, ⟨59, true, (123811/1000000)⟩, ⟨357, true, (35679/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨346, true, (15393/125000)⟩, ⟨279, true, (13823/100000)⟩, ⟨129, true, (120583/1000000)⟩, ⟨48, true, (62813/500000)⟩, ⟨14, true, (102197/500000)⟩, ⟨59, true, (123811/1000000)⟩, ⟨357, true, (35679/250000)⟩, ⟨489, true, (107883/1000000)⟩, ⟨356, true, (163379/1000000)⟩, ⟨126, true, (14211/125000)⟩, ⟨15, true, (12797/100000)⟩, ⟨16, true, (27939/200000)⟩, ⟨156, true, (39719/125000)⟩, ⟨149, true, (307973/1000000)⟩, ⟨247, true, (331297/1000000)⟩, ⟨245, true, (369103/1000000)⟩, ⟨237, true, (73909/250000)⟩, ⟨56, true, (338387/1000000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨13, true, (325183/1000000)⟩, ⟨249, true, (704649/1000000)⟩, ⟨35, true, (354743/500000)⟩, ⟨347, true, (41743/250000)⟩, ⟨67, true, (152387/1000000)⟩, ⟨478, true, (1553/15625)⟩, ⟨179, true, (121973/1000000)⟩, ⟨25, true, (71561/200000)⟩, ⟨156, false, (680887/1000000)⟩, ⟨469, false, (627527/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨148, true, (29951/250000)⟩, ⟨145, false, (14044450579/25000000000)⟩, ⟨139, false, (86170704007/125000000000)⟩, ⟨359, false, (149791/200000)⟩, ⟨358, false, (28749859437/55000000000)⟩, ⟨135, false, (21817/25000)⟩, ⟨349, false, (10285838263/12500000000)⟩, ⟨289, false, (35051/40000)⟩, ⟨124, false, (35017645701/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (131191601321/200000000000)⟩, ⟨49, false, (6709356621/8000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (103737910353/125000000000)⟩, ⟨38, false, (38932877069/68750000000)⟩, ⟨13, false, (8199504927/12500000000)⟩, ⟨35, false, (21817/25000)⟩, ⟨28, false, (148596291887/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (442884441429/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10955549421/25000000000)⟩, ⟨345, true, (3183/25000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (47649820383/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 28, 29, 31, 34, 40, 41, 52, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 23, [26, 56, 69, 4, 77, 72, 32], ⟨27, true, (171951/1000000)⟩⟩, ⟨.polynomial 25, [22, 57, 11, 23, 20, 60, 37], ⟨47, true, (134747/1000000)⟩⟩, ⟨.polynomial 59, [23, 27, 12, 63, 21, 53, 38], ⟨79, true, (29491/200000)⟩⟩, ⟨.polynomial 28, [2, 80, 72], ⟨25, true, (357951/1000000)⟩⟩, ⟨.polynomial 31, [82, 15, 66], ⟨13, true, (65139/200000)⟩⟩, ⟨.polynomial 33, [79, 75, 13], ⟨235, true, (349379/1000000)⟩⟩, ⟨.polynomial 37, [75, 7, 57], ⟨259, true, (32423/100000)⟩⟩, ⟨.polynomial 65, [13, 68, 58], ⟨359, true, (82179/250000)⟩⟩]
def state41 : List Endpoint := [⟨359, true, (82179/250000)⟩, ⟨259, true, (32423/100000)⟩, ⟨235, true, (349379/1000000)⟩, ⟨13, true, (65139/200000)⟩, ⟨25, true, (357951/1000000)⟩, ⟨79, true, (29491/200000)⟩, ⟨47, true, (134747/1000000)⟩, ⟨27, true, (171951/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 62, [25, 51], ⟨46, true, (110149/1000000)⟩⟩, ⟨.polynomial 60, [25, 38], ⟨234, true, (123109/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [60, 81, 1, 89, 28, 83, 74], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [59, 78, 86, 90, 9, 25, 35], ⟨467, true, (14539/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [59, 20, 29, 90, 7, 22], ⟨16, true, (139927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [59, 75, 0, 91, 16, 77, 44], ⟨468, true, (4057/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [60, 76, 1, 92, 11, 75, 39], ⟨679, true, (26207/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [58, 74, 92, 13, 91, 28, 68], ⟨179, true, (60987/500000)⟩⟩]
def state42 : List Endpoint := [⟨179, true, (60987/500000)⟩, ⟨679, true, (26207/250000)⟩, ⟨468, true, (4057/40000)⟩, ⟨16, true, (139927/1000000)⟩, ⟨467, true, (14539/100000)⟩, ⟨368, true, (60987/500000)⟩, ⟨234, true, (123109/1000000)⟩, ⟨46, true, (110149/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [46, 68, 39, 93, 19, 74, 2], ⟨478, true, (49697/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [58, 79, 26, 91, 32, 83, 77], ⟨456, true, (2861/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [58, 0, 88, 89, 38, 11], ⟨269, true, (69337/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [48, 7, 87, 90, 21, 32, 3], ⟨169, true, (149991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [54, 71, 81, 26, 82, 32, 0], ⟨167, true, (131767/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [53, 75, 77, 80, 12, 38, 8], ⟨67, true, (76431/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [54, 76, 78, 81, 22, 30, 84], ⟨367, true, (109641/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [51, 8, 78, 11, 43, 4], ⟨279, true, (69131/500000)⟩⟩]
def state43 : List Endpoint := [⟨279, true, (69131/500000)⟩, ⟨367, true, (109641/1000000)⟩, ⟨67, true, (76431/500000)⟩, ⟨167, true, (131767/1000000)⟩, ⟨169, true, (149991/1000000)⟩, ⟨269, true, (69337/500000)⟩, ⟨456, true, (2861/15625)⟩, ⟨478, true, (49697/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨279, true, (69131/500000)⟩, ⟨367, true, (109641/1000000)⟩, ⟨67, true, (76431/500000)⟩, ⟨167, true, (131767/1000000)⟩, ⟨456, true, (2861/15625)⟩, ⟨478, true, (49697/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨679, true, (26207/250000)⟩, ⟨16, true, (139927/1000000)⟩, ⟨467, true, (14539/100000)⟩, ⟨368, true, (60987/500000)⟩, ⟨234, true, (123109/1000000)⟩, ⟨46, true, (110149/1000000)⟩, ⟨359, true, (82179/250000)⟩, ⟨235, true, (349379/1000000)⟩, ⟨25, true, (357951/1000000)⟩, ⟨346, true, (15393/125000)⟩, ⟨129, true, (120583/1000000)⟩, ⟨59, true, (123811/1000000)⟩, ⟨489, true, (107883/1000000)⟩, ⟨15, true, (12797/100000)⟩, ⟨35, true, (354743/500000)⟩, ⟨156, false, (680887/1000000)⟩, ⟨469, false, (627527/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨148, true, (29951/250000)⟩, ⟨145, false, (14044450579/25000000000)⟩, ⟨139, false, (86170704007/125000000000)⟩, ⟨359, false, (149791/200000)⟩, ⟨358, false, (28749859437/55000000000)⟩, ⟨135, false, (21817/25000)⟩, ⟨349, false, (10285838263/12500000000)⟩, ⟨289, false, (35051/40000)⟩, ⟨124, false, (35017645701/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (6709356621/8000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (103737910353/125000000000)⟩, ⟨38, false, (38932877069/68750000000)⟩, ⟨13, false, (8199504927/12500000000)⟩, ⟨35, false, (21817/25000)⟩, ⟨28, false, (148596291887/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (442884441429/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10955549421/25000000000)⟩, ⟨345, true, (3183/25000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (47649820383/100000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 20, 24, 26, 29, 31, 34, 45, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [22, 3, 45, 47, 58, 57, 16], ⟨347, true, (166987/1000000)⟩⟩, ⟨.polynomial 42, [22, 40], ⟨58, true, (99537/250000)⟩⟩, ⟨.polynomial 43, [3, 47], ⟨35, true, (709491/1000000)⟩⟩, ⟨.polynomial 44, [63, 10], ⟨249, true, (352339/500000)⟩⟩, ⟨.polynomial 63, [74, 16, 67], ⟨24, true, (296149/1000000)⟩⟩, ⟨.polynomial 46, [74, 13, 59], ⟨13, true, (325927/1000000)⟩⟩, ⟨.polynomial 47, [75, 72, 16], ⟨38, true, (153987/500000)⟩⟩, ⟨.polynomial 48, [75, 9, 52], ⟨56, true, (169431/500000)⟩⟩]
def state44 : List Endpoint := [⟨56, true, (169431/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨13, true, (325927/1000000)⟩, ⟨24, true, (296149/1000000)⟩, ⟨249, true, (352339/500000)⟩, ⟨35, true, (709491/1000000)⟩, ⟨58, true, (99537/250000)⟩, ⟨347, true, (166987/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 49, [73, 68, 9], ⟨237, true, (295641/1000000)⟩⟩, ⟨.polynomial 0, [72, 71, 13], ⟨245, true, (23069/62500)⟩⟩, ⟨.polynomial 50, [73, 70, 19], ⟨247, true, (33139/100000)⟩⟩, ⟨.polynomial 52, [72, 11, 55], ⟨259, true, (162131/500000)⟩⟩, ⟨.polynomial 54, [61, 60, 18], ⟨149, true, (153987/500000)⟩⟩, ⟨.polynomial 55, [60, 58, 16], ⟨156, true, (317767/1000000)⟩⟩, ⟨.polynomial 61, [8, 6, 83, 34, 55], ⟨16, true, (28039/200000)⟩⟩, ⟨.polynomial 2, [12, 82, 9, 33, 53], ⟨15, true, (12813/100000)⟩⟩]
def state45 : List Endpoint := [⟨15, true, (12813/100000)⟩, ⟨16, true, (28039/200000)⟩, ⟨156, true, (317767/1000000)⟩, ⟨149, true, (153987/500000)⟩, ⟨259, true, (162131/500000)⟩, ⟨247, true, (33139/100000)⟩, ⟨245, true, (23069/62500)⟩, ⟨237, true, (295641/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 3, [11, 33, 87, 12, 50], ⟨29, true, (2313/20000)⟩⟩, ⟨.polynomial 5, [80, 5, 13, 79, 52], ⟨269, true, (138683/1000000)⟩⟩, ⟨.polynomial 7, [15, 72, 87, 73, 58], ⟨356, true, (8169/50000)⟩⟩, ⟨.polynomial 56, [30, 38, 15, 75, 51], ⟨248, true, (47891/500000)⟩⟩, ⟨.polynomial 8, [0, 70, 16, 71, 55], ⟨489, true, (6743/62500)⟩⟩, ⟨.polynomial 64, [18, 82, 89, 35, 64], ⟨357, true, (142717/1000000)⟩⟩, ⟨.polynomial 57, [19, 68, 6, 35, 53], ⟨59, true, (3871/31250)⟩⟩, ⟨.polynomial 11, [17, 10, 90, 80, 51], ⟨14, true, (102363/500000)⟩⟩]
def state46 : List Endpoint := [⟨14, true, (102363/500000)⟩, ⟨59, true, (3871/31250)⟩, ⟨357, true, (142717/1000000)⟩, ⟨489, true, (6743/62500)⟩, ⟨248, true, (47891/500000)⟩, ⟨356, true, (8169/50000)⟩, ⟨269, true, (138683/1000000)⟩, ⟨29, true, (2313/20000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 12, [17, 75, 22, 80, 54], ⟨48, true, (31407/250000)⟩⟩, ⟨.polynomial 13, [8, 12, 92, 21, 61], ⟨129, true, (12061/100000)⟩⟩, ⟨.polynomial 14, [22, 33, 8, 74, 49], ⟨279, true, (34567/250000)⟩⟩, ⟨.polynomial 22, [14, 92, 1, 43, 23, 81, 61], ⟨369, true, (124541/1000000)⟩⟩, ⟨.polynomial 58, [8, 0, 7, 93, 24, 38, 61], ⟨346, true, (123151/1000000)⟩⟩, ⟨.polynomial 23, [44, 78, 90, 5, 97, 93, 56], ⟨27, true, (172031/1000000)⟩⟩, ⟨.polynomial 25, [27, 79, 14, 29, 24, 82, 61], ⟨47, true, (6743/50000)⟩⟩, ⟨.polynomial 59, [28, 37, 15, 84, 25, 75, 62], ⟨79, true, (147553/1000000)⟩⟩]
def state47 : List Endpoint := [⟨79, true, (147553/1000000)⟩, ⟨47, true, (6743/50000)⟩, ⟨27, true, (172031/1000000)⟩, ⟨346, true, (123151/1000000)⟩, ⟨369, true, (124541/1000000)⟩, ⟨279, true, (34567/250000)⟩, ⟨129, true, (12061/100000)⟩, ⟨48, true, (31407/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 28, [2, 100, 93], ⟨25, true, (358031/1000000)⟩⟩, ⟨.polynomial 31, [102, 18, 87], ⟨13, true, (65239/200000)⟩⟩, ⟨.polynomial 37, [95, 7, 78], ⟨259, true, (81067/250000)⟩⟩, ⟨.polynomial 65, [13, 88, 79], ⟨359, true, (328717/1000000)⟩⟩, ⟨.polynomial 62, [28, 73], ⟨46, true, (3447/31250)⟩⟩, ⟨.polynomial 60, [28, 61], ⟨234, true, (123111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 97, 104, 108, 7, 27, 43], ⟨467, true, (145427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [80, 20, 31, 108, 5, 23], ⟨16, true, (35079/250000)⟩⟩]
def state48 : List Endpoint := [⟨16, true, (35079/250000)⟩, ⟨467, true, (145427/1000000)⟩, ⟨234, true, (123111/1000000)⟩, ⟨46, true, (3447/31250)⟩, ⟨359, true, (328717/1000000)⟩, ⟨259, true, (81067/250000)⟩, ⟨13, true, (65239/200000)⟩, ⟨25, true, (358031/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨16, true, (35079/250000)⟩, ⟨467, true, (145427/1000000)⟩, ⟨234, true, (123111/1000000)⟩, ⟨46, true, (3447/31250)⟩, ⟨359, true, (328717/1000000)⟩, ⟨259, true, (81067/250000)⟩, ⟨25, true, (358031/1000000)⟩, ⟨79, true, (147553/1000000)⟩, ⟨346, true, (123151/1000000)⟩, ⟨129, true, (12061/100000)⟩, ⟨48, true, (31407/250000)⟩, ⟨59, true, (3871/31250)⟩, ⟨357, true, (142717/1000000)⟩, ⟨489, true, (6743/62500)⟩, ⟨356, true, (8169/50000)⟩, ⟨15, true, (12813/100000)⟩, ⟨156, true, (317767/1000000)⟩, ⟨149, true, (153987/500000)⟩, ⟨245, true, (23069/62500)⟩, ⟨56, true, (169431/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨249, true, (352339/500000)⟩, ⟨67, true, (76431/500000)⟩, ⟨456, true, (2861/15625)⟩, ⟨179, true, (60987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨156, false, (680887/1000000)⟩, ⟨469, false, (627527/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨148, true, (29951/250000)⟩, ⟨145, false, (14044450579/25000000000)⟩, ⟨139, false, (86170704007/125000000000)⟩, ⟨359, false, (149791/200000)⟩, ⟨135, false, (21817/25000)⟩, ⟨349, false, (10285838263/12500000000)⟩, ⟨289, false, (35051/40000)⟩, ⟨124, false, (35017645701/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (6709356621/8000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (103737910353/125000000000)⟩, ⟨13, false, (8199504927/12500000000)⟩, ⟨35, false, (21817/25000)⟩, ⟨28, false, (148596291887/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10955549421/25000000000)⟩, ⟨345, true, (3183/25000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (47649820383/100000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 7, 8, 11, 14, 15, 17, 18, 19, 21, 24, 26, 27, 30, 32, 33, 36, 42, 44, 46, 50, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [42, 56, 0, 70, 10, 57, 30], ⟨468, true, (50713/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [43, 57, 1, 71, 8, 56, 25], ⟨679, true, (52421/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [31, 49, 24, 71, 12, 55, 1], ⟨478, true, (19879/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [41, 26, 66, 67, 24, 8], ⟨269, true, (34671/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [32, 5, 65, 68, 13, 21, 28], ⟨169, true, (150009/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [38, 51, 60, 17, 61, 21, 0], ⟨167, true, (131773/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [37, 55, 57, 60, 9, 25, 6], ⟨67, true, (153109/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [38, 56, 58, 61, 15, 21, 63], ⟨367, true, (54821/500000)⟩⟩]
def state49 : List Endpoint := [⟨367, true, (54821/500000)⟩, ⟨67, true, (153109/1000000)⟩, ⟨167, true, (131773/1000000)⟩, ⟨169, true, (150009/1000000)⟩, ⟨269, true, (34671/250000)⟩, ⟨478, true, (19879/200000)⟩, ⟨679, true, (52421/500000)⟩, ⟨468, true, (50713/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [35, 6, 58, 9, 29, 4], ⟨279, true, (34571/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [35, 3, 56, 58, 68, 67, 17], ⟨347, true, (10437/62500)⟩⟩, ⟨.polynomial 43, [2, 57], ⟨35, true, (177373/250000)⟩⟩, ⟨.polynomial 44, [72, 9], ⟨249, true, (176173/250000)⟩⟩, ⟨.polynomial 63, [83, 15, 76], ⟨24, true, (18519/62500)⟩⟩, ⟨.polynomial 46, [83, 13, 69], ⟨13, true, (81579/250000)⟩⟩, ⟨.polynomial 48, [83, 7, 61], ⟨56, true, (339109/1000000)⟩⟩, ⟨.polynomial 50, [79, 76, 16], ⟨247, true, (331427/1000000)⟩⟩]
def state50 : List Endpoint := [⟨247, true, (331427/1000000)⟩, ⟨56, true, (339109/1000000)⟩, ⟨13, true, (81579/250000)⟩, ⟨24, true, (18519/62500)⟩, ⟨249, true, (176173/250000)⟩, ⟨35, true, (177373/250000)⟩, ⟨347, true, (10437/62500)⟩, ⟨279, true, (34571/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 52, [78, 7, 62], ⟨259, true, (81071/250000)⟩⟩, ⟨.polynomial 55, [66, 64, 11], ⟨156, true, (317773/1000000)⟩⟩, ⟨.polynomial 61, [4, 3, 88, 33, 61], ⟨16, true, (28091/200000)⟩⟩, ⟨.polynomial 2, [8, 87, 5, 30, 60], ⟨15, true, (32053/250000)⟩⟩, ⟨.polynomial 3, [7, 29, 92, 8, 57], ⟨29, true, (57841/500000)⟩⟩, ⟨.polynomial 5, [85, 4, 9, 84, 59], ⟨269, true, (2167/15625)⟩⟩, ⟨.polynomial 56, [24, 35, 10, 79, 57], ⟨248, true, (19157/200000)⟩⟩, ⟨.polynomial 8, [0, 75, 11, 76, 61], ⟨489, true, (10789/100000)⟩⟩]
def state51 : List Endpoint := [⟨489, true, (10789/100000)⟩, ⟨248, true, (19157/200000)⟩, ⟨269, true, (2167/15625)⟩, ⟨29, true, (57841/500000)⟩, ⟨15, true, (32053/250000)⟩, ⟨16, true, (28091/200000)⟩, ⟨156, true, (317773/1000000)⟩, ⟨259, true, (81071/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 57, [13, 72, 4, 28, 58], ⟨59, true, (123903/1000000)⟩⟩, ⟨.polynomial 11, [11, 42, 93, 83, 57], ⟨14, true, (2049/10000)⟩⟩, ⟨.polynomial 13, [5, 43, 94, 14, 65], ⟨129, true, (120623/1000000)⟩⟩, ⟨.polynomial 22, [44, 93, 0, 35, 15, 83, 64], ⟨369, true, (62273/500000)⟩⟩, ⟨.polynomial 58, [5, 0, 4, 94, 16, 53, 64], ⟨346, true, (61577/500000)⟩⟩, ⟨.polynomial 23, [35, 80, 91, 3, 98, 94, 60], ⟨27, true, (172073/1000000)⟩⟩, ⟨.polynomial 25, [19, 81, 10, 20, 16, 84, 64], ⟨47, true, (67459/500000)⟩⟩, ⟨.polynomial 59, [20, 55, 11, 86, 17, 77, 65], ⟨79, true, (147603/1000000)⟩⟩]
def state52 : List Endpoint := [⟨79, true, (147603/1000000)⟩, ⟨47, true, (67459/500000)⟩, ⟨27, true, (172073/1000000)⟩, ⟨346, true, (61577/500000)⟩, ⟨369, true, (62273/500000)⟩, ⟨129, true, (120623/1000000)⟩, ⟨14, true, (2049/10000)⟩, ⟨59, true, (123903/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨79, true, (147603/1000000)⟩, ⟨47, true, (67459/500000)⟩, ⟨27, true, (172073/1000000)⟩, ⟨346, true, (61577/500000)⟩, ⟨129, true, (120623/1000000)⟩, ⟨59, true, (123903/1000000)⟩, ⟨489, true, (10789/100000)⟩, ⟨269, true, (2167/15625)⟩, ⟨15, true, (32053/250000)⟩, ⟨16, true, (28091/200000)⟩, ⟨156, true, (317773/1000000)⟩, ⟨247, true, (331427/1000000)⟩, ⟨56, true, (339109/1000000)⟩, ⟨249, true, (176173/250000)⟩, ⟨35, true, (177373/250000)⟩, ⟨478, true, (19879/200000)⟩, ⟨234, true, (123111/1000000)⟩, ⟨359, true, (328717/1000000)⟩, ⟨357, true, (142717/1000000)⟩, ⟨356, true, (8169/50000)⟩, ⟨149, true, (153987/500000)⟩, ⟨245, true, (23069/62500)⟩, ⟨38, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨156, false, (680887/1000000)⟩, ⟨469, false, (627527/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨145, false, (14044450579/25000000000)⟩, ⟨139, false, (86170704007/125000000000)⟩, ⟨359, false, (149791/200000)⟩, ⟨135, false, (21817/25000)⟩, ⟨349, false, (10285838263/12500000000)⟩, ⟨289, false, (35051/40000)⟩, ⟨124, false, (35017645701/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (6709356621/8000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (103737910353/125000000000)⟩, ⟨13, false, (8199504927/12500000000)⟩, ⟨35, false, (21817/25000)⟩, ⟨28, false, (148596291887/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10955549421/25000000000)⟩, ⟨345, true, (3183/25000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (47649820383/100000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 5, 7, 8, 10, 12, 13, 14, 16, 17, 20, 21, 29, 34, 36, 44, 46, 49, 50, 52, 56, 57, 58, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 28, [2, 66, 59], ⟨25, true, (358073/1000000)⟩⟩, ⟨.polynomial 31, [68, 10, 54], ⟨13, true, (65291/200000)⟩⟩, ⟨.polynomial 66, [3, 68, 53], ⟨45, true, (160459/500000)⟩⟩, ⟨.polynomial 62, [15, 40], ⟨46, true, (6899/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [46, 63, 70, 6, 1, 25], ⟨457, true, (46501/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [46, 62, 69, 73, 6, 16, 20], ⟨467, true, (36361/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [46, 25, 18, 73, 4, 14], ⟨16, true, (70259/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [46, 60, 0, 74, 7, 59, 30], ⟨679, true, (104849/1000000)⟩⟩]
def state53 : List Endpoint := [⟨679, true, (104849/1000000)⟩, ⟨16, true, (70259/500000)⟩, ⟨467, true, (36361/250000)⟩, ⟨457, true, (46501/500000)⟩, ⟨46, true, (6899/62500)⟩, ⟨45, true, (160459/500000)⟩, ⟨13, true, (65291/200000)⟩, ⟨25, true, (358073/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [35, 2, 66, 69, 12, 28, 31], ⟨169, true, (75009/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [39, 52, 61, 27, 62, 19, 0], ⟨167, true, (5271/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [38, 56, 58, 5, 6, 22, 3], ⟨67, true, (153237/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [37, 3, 58, 5, 24, 18], ⟨279, true, (27659/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [37, 2, 56, 58, 68, 67, 15], ⟨347, true, (83497/500000)⟩⟩, ⟨.polynomial 44, [71, 5], ⟨249, true, (704699/1000000)⟩⟩, ⟨.polynomial 63, [82, 10, 75], ⟨24, true, (4631/15625)⟩⟩, ⟨.polynomial 46, [82, 8, 68], ⟨13, true, (163259/500000)⟩⟩]
def state54 : List Endpoint := [⟨13, true, (163259/500000)⟩, ⟨24, true, (4631/15625)⟩, ⟨249, true, (704699/1000000)⟩, ⟨347, true, (83497/500000)⟩, ⟨279, true, (27659/200000)⟩, ⟨67, true, (153237/1000000)⟩, ⟨167, true, (5271/40000)⟩, ⟨169, true, (75009/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 67, [17, 82, 11], ⟨45, true, (8023/25000)⟩⟩, ⟨.polynomial 48, [83, 6, 61], ⟨56, true, (339237/1000000)⟩⟩, ⟨.polynomial 50, [79, 76, 12], ⟨247, true, (82861/250000)⟩⟩, ⟨.polynomial 52, [78, 7, 62], ⟨259, true, (64859/200000)⟩⟩, ⟨.polynomial 55, [66, 64, 10], ⟨156, true, (12711/40000)⟩⟩, ⟨.polynomial 61, [5, 3, 88, 29, 61], ⟨16, true, (14059/100000)⟩⟩, ⟨.polynomial 2, [36, 87, 6, 27, 60], ⟨15, true, (25651/200000)⟩⟩, ⟨.polynomial 3, [8, 27, 92, 9, 57], ⟨29, true, (115699/1000000)⟩⟩]
def state55 : List Endpoint := [⟨29, true, (115699/1000000)⟩, ⟨15, true, (25651/200000)⟩, ⟨16, true, (14059/100000)⟩, ⟨156, true, (12711/40000)⟩, ⟨259, true, (64859/200000)⟩, ⟨247, true, (82861/250000)⟩, ⟨56, true, (339237/1000000)⟩, ⟨45, true, (8023/25000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 5, [85, 4, 10, 84, 59], ⟨269, true, (13869/100000)⟩⟩, ⟨.polynomial 56, [41, 31, 11, 79, 57], ⟨248, true, (47893/500000)⟩⟩, ⟨.polynomial 8, [0, 75, 12, 76, 61], ⟨489, true, (107891/1000000)⟩⟩, ⟨.polynomial 68, [10, 86, 93, 48, 69], ⟨457, true, (93003/1000000)⟩⟩, ⟨.polynomial 57, [42, 73, 5, 45, 59], ⟨59, true, (123919/1000000)⟩⟩, ⟨.polynomial 11, [13, 49, 94, 84, 58], ⟨14, true, (20499/100000)⟩⟩, ⟨.polynomial 13, [6, 50, 95, 16, 66], ⟨129, true, (12063/100000)⟩⟩, ⟨.polynomial 22, [51, 94, 0, 34, 17, 84, 65], ⟨369, true, (31137/250000)⟩⟩]
def state56 : List Endpoint := [⟨369, true, (31137/250000)⟩, ⟨129, true, (12063/100000)⟩, ⟨14, true, (20499/100000)⟩, ⟨59, true, (123919/1000000)⟩, ⟨457, true, (93003/1000000)⟩, ⟨489, true, (107891/1000000)⟩, ⟨248, true, (47893/500000)⟩, ⟨269, true, (13869/100000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨369, true, (31137/250000)⟩, ⟨129, true, (12063/100000)⟩, ⟨14, true, (20499/100000)⟩, ⟨59, true, (123919/1000000)⟩, ⟨457, true, (93003/1000000)⟩, ⟨489, true, (107891/1000000)⟩, ⟨248, true, (47893/500000)⟩, ⟨269, true, (13869/100000)⟩, ⟨15, true, (25651/200000)⟩, ⟨16, true, (14059/100000)⟩, ⟨156, true, (12711/40000)⟩, ⟨247, true, (82861/250000)⟩, ⟨56, true, (339237/1000000)⟩, ⟨13, true, (163259/500000)⟩, ⟨249, true, (704699/1000000)⟩, ⟨347, true, (83497/500000)⟩, ⟨25, true, (358073/1000000)⟩, ⟨35, true, (177373/250000)⟩, ⟨478, true, (19879/200000)⟩, ⟨357, true, (142717/1000000)⟩, ⟨356, true, (8169/50000)⟩, ⟨149, true, (153987/500000)⟩, ⟨245, true, (23069/62500)⟩, ⟨38, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨156, false, (680887/1000000)⟩, ⟨469, false, (627527/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨145, false, (14044450579/25000000000)⟩, ⟨359, false, (149791/200000)⟩, ⟨135, false, (21817/25000)⟩, ⟨289, false, (35051/40000)⟩, ⟨124, false, (35017645701/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (6709356621/8000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (103737910353/125000000000)⟩, ⟨13, false, (8199504927/12500000000)⟩, ⟨35, false, (21817/25000)⟩, ⟨28, false, (148596291887/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10955549421/25000000000)⟩, ⟨345, true, (3183/25000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (47649820383/100000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 16, 18, 19, 31, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 58, [6, 0, 5, 58, 14, 25, 32], ⟨346, true, (30789/250000)⟩⟩, ⟨.polynomial 23, [17, 47, 55, 3, 62, 58, 30], ⟨27, true, (34419/200000)⟩⟩, ⟨.polynomial 25, [19, 48, 10, 17, 15, 6, 33], ⟨47, true, (134949/1000000)⟩⟩, ⟨.polynomial 59, [20, 27, 11, 50, 16, 45, 34], ⟨79, true, (147629/1000000)⟩⟩, ⟨.polynomial 31, [66, 13, 52], ⟨13, true, (32659/100000)⟩⟩, ⟨.polynomial 66, [2, 66, 9], ⟨45, true, (40119/125000)⟩⟩, ⟨.polynomial 62, [18, 42], ⟨46, true, (55213/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [48, 61, 68, 5, 1, 29], ⟨457, true, (93007/1000000)⟩⟩]
def state57 : List Endpoint := [⟨457, true, (93007/1000000)⟩, ⟨46, true, (55213/500000)⟩, ⟨45, true, (40119/125000)⟩, ⟨13, true, (32659/100000)⟩, ⟨79, true, (147629/1000000)⟩, ⟨47, true, (134949/1000000)⟩, ⟨27, true, (34419/200000)⟩, ⟨346, true, (30789/250000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [48, 60, 67, 71, 5, 19, 26], ⟨467, true, (36363/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [48, 29, 21, 71, 4, 17], ⟨16, true, (140623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [48, 58, 0, 72, 6, 57, 34], ⟨679, true, (26213/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [39, 2, 64, 67, 12, 32, 35], ⟨169, true, (150023/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [42, 54, 59, 31, 60, 22, 0], ⟨167, true, (2059/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [42, 57, 59, 5, 6, 25, 3], ⟨67, true, (19163/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [43, 58, 60, 6, 13, 34, 62], ⟨367, true, (109643/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [42, 4, 60, 6, 29, 22], ⟨279, true, (1383/10000)⟩⟩]
def state58 : List Endpoint := [⟨279, true, (1383/10000)⟩, ⟨367, true, (109643/1000000)⟩, ⟨67, true, (19163/125000)⟩, ⟨167, true, (2059/15625)⟩, ⟨169, true, (150023/1000000)⟩, ⟨679, true, (26213/250000)⟩, ⟨16, true, (140623/1000000)⟩, ⟨467, true, (36363/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [42, 3, 59, 60, 67, 66, 15], ⟨347, true, (33399/200000)⟩⟩, ⟨.polynomial 43, [2, 60], ⟨35, true, (709493/1000000)⟩⟩, ⟨.polynomial 44, [71, 7], ⟨249, true, (352351/500000)⟩⟩, ⟨.polynomial 63, [82, 12, 75], ⟨24, true, (148213/500000)⟩⟩, ⟨.polynomial 46, [82, 10, 68], ⟨13, true, (326623/1000000)⟩⟩, ⟨.polynomial 67, [18, 82, 13], ⟨45, true, (80239/250000)⟩⟩, ⟨.polynomial 48, [83, 8, 65], ⟨56, true, (42413/125000)⟩⟩, ⟨.polynomial 50, [79, 76, 14], ⟨247, true, (82863/250000)⟩⟩]
def state59 : List Endpoint := [⟨247, true, (82863/250000)⟩, ⟨56, true, (42413/125000)⟩, ⟨45, true, (80239/250000)⟩, ⟨13, true, (326623/1000000)⟩, ⟨24, true, (148213/500000)⟩, ⟨249, true, (352351/500000)⟩, ⟨35, true, (709493/1000000)⟩, ⟨347, true, (33399/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨247, true, (82863/250000)⟩, ⟨56, true, (42413/125000)⟩, ⟨45, true, (80239/250000)⟩, ⟨13, true, (326623/1000000)⟩, ⟨24, true, (148213/500000)⟩, ⟨249, true, (352351/500000)⟩, ⟨35, true, (709493/1000000)⟩, ⟨347, true, (33399/200000)⟩, ⟨279, true, (1383/10000)⟩, ⟨679, true, (26213/250000)⟩, ⟨346, true, (30789/250000)⟩, ⟨129, true, (12063/100000)⟩, ⟨59, true, (123919/1000000)⟩, ⟨15, true, (25651/200000)⟩, ⟨478, true, (19879/200000)⟩, ⟨357, true, (142717/1000000)⟩, ⟨356, true, (8169/50000)⟩, ⟨149, true, (153987/500000)⟩, ⟨245, true, (23069/62500)⟩, ⟨38, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨469, false, (627527/1000000)⟩, ⟨135, false, (21817/25000)⟩, ⟨124, false, (35017645701/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (6709356621/8000000000)⟩, ⟨39, false, (103737910353/125000000000)⟩, ⟨13, false, (8199504927/12500000000)⟩, ⟨35, false, (21817/25000)⟩, ⟨28, false, (148596291887/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 23, 25, 27, 32, 42, 43, 44, 45, 46, 47, 48, 51, 55, 57, 58, 59, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 76, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 52, [38, 8, 31], ⟨259, true, (3243/10000)⟩⟩, ⟨.polynomial 61, [4, 2, 46, 14, 29], ⟨16, true, (140661/1000000)⟩⟩, ⟨.polynomial 2, [8, 45, 5, 14, 28], ⟨15, true, (128277/1000000)⟩⟩, ⟨.polynomial 3, [7, 14, 50, 8, 26], ⟨29, true, (115707/1000000)⟩⟩, ⟨.polynomial 5, [44, 3, 9, 43, 28], ⟨269, true, (138691/1000000)⟩⟩, ⟨.polynomial 68, [7, 43, 49, 23, 35], ⟨457, true, (5813/62500)⟩⟩, ⟨.polynomial 13, [2, 23, 49, 11, 31], ⟨129, true, (120633/1000000)⟩⟩, ⟨.polynomial 14, [12, 16, 2, 39, 28], ⟨279, true, (138301/1000000)⟩⟩]
def state60 : List Endpoint := [⟨279, true, (138301/1000000)⟩, ⟨129, true, (120633/1000000)⟩, ⟨457, true, (5813/62500)⟩, ⟨269, true, (138691/1000000)⟩, ⟨29, true, (115707/1000000)⟩, ⟨15, true, (128277/1000000)⟩, ⟨16, true, (140661/1000000)⟩, ⟨259, true, (3243/10000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 22, [25, 49, 1, 18, 13, 43, 31], ⟨369, true, (124549/1000000)⟩⟩, ⟨.polynomial 25, [15, 42, 6, 16, 12, 3, 31], ⟨47, true, (134967/1000000)⟩⟩, ⟨.polynomial 59, [16, 30, 7, 44, 13, 41, 32], ⟨79, true, (147643/1000000)⟩⟩, ⟨.polynomial 31, [56, 9, 46], ⟨13, true, (326661/1000000)⟩⟩, ⟨.polynomial 69, [53, 7, 3], ⟨239, true, (4453/12500)⟩⟩, ⟨.polynomial 37, [51, 5, 44], ⟨259, true, (324301/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [43, 51, 56, 60, 4, 14, 28], ⟨467, true, (9091/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [43, 31, 16, 60, 3, 12], ⟨16, true, (70339/500000)⟩⟩]
def state61 : List Endpoint := [⟨16, true, (70339/500000)⟩, ⟨467, true, (9091/62500)⟩, ⟨259, true, (324301/1000000)⟩, ⟨239, true, (4453/12500)⟩, ⟨13, true, (326661/1000000)⟩, ⟨79, true, (147643/1000000)⟩, ⟨47, true, (134967/1000000)⟩, ⟨369, true, (124549/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨16, true, (70339/500000)⟩, ⟨467, true, (9091/62500)⟩, ⟨259, true, (324301/1000000)⟩, ⟨239, true, (4453/12500)⟩, ⟨13, true, (326661/1000000)⟩, ⟨79, true, (147643/1000000)⟩, ⟨269, true, (138691/1000000)⟩, ⟨249, true, (352351/500000)⟩, ⟨35, true, (709493/1000000)⟩, ⟨357, true, (142717/1000000)⟩, ⟨149, true, (153987/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨469, false, (627527/1000000)⟩, ⟨13, false, (8199504927/12500000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 11, 21, 22, 31, 33, 35, 36, 37, 43, 48, 49, 50, 51, 52, 57, 58, 61] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [14, 18, 0, 22, 5, 17, 12], ⟨679, true, (52427/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [14, 0, 16, 2, 8, 7], ⟨279, true, (138303/1000000)⟩⟩]
def state62 : List Endpoint := [⟨279, true, (138303/1000000)⟩, ⟨679, true, (52427/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-153987/500000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-709493/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-326661/1000000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-4453/12500),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-352351/500000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-324301/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-153987/500000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-138691/1000000),[])]
def factor11 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-142717/1000000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-138303/1000000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
def factor16 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
def factor21 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (709493/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((709493/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (326661/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((326661/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (4453/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((4453/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (352351/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((352351/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (324301/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((324301/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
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
  · have he := hb (⟨269, true, (138691/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((138691/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (142717/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((142717/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (138303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((138303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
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

def terminalBox : Box := [((6217/50000),(62633/125000)), ((61891/500000),(515699/1000000)), ((2731/5000),(27241/31250)), ((84909/200000),(27241/31250)), ((429371/1000000),(27241/31250)), ((266367/500000),(43783/50000)), ((262459/1000000),(320869/500000)), ((6217/50000),(91177/200000)), ((253781/1000000),(364597/500000)), ((546803/1000000),(220/251)), ((72937/100000),1), ((14701/100000),(31657/55000)), ((61891/500000),(527801/1000000)), ((48971/62500),1)]

def box0 : Box := [((124169/1000000),(62689/125000)), ((4949/40000),(12911/25000)), ((108913/200000),(872327/1000000)), ((106131/250000),(21817/25000)), ((429083/1000000),(21817/25000)), ((532111/1000000),(875831/1000000)), ((131179/500000),(160697/250000)), ((124169/1000000),(456531/1000000)), ((63307/250000),(365223/500000)), ((546459/1000000),(220/251)), ((36321/50000),1), ((72131/500000),(31657/55000)), ((4949/40000),(527879/1000000)), ((156631/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(72131/500000)⟩, ⟨1,2,true,(108913/200000)⟩, ⟨2,0,false,(62689/125000)⟩, ⟨3,1,false,(12911/25000)⟩, ⟨4,12,false,(527879/1000000)⟩, ⟨5,4,true,(429083/1000000)⟩, ⟨6,2,false,(872327/1000000)⟩, ⟨6,10,true,(36321/50000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124169/1000000),(62689/125000)), ((4949/40000),(12911/25000)), ((108913/200000),(872327/1000000)), ((106131/250000),(21817/25000)), ((429083/1000000),(21817/25000)), ((532111/1000000),(875831/1000000)), ((16401/62500),(642409/1000000)), ((124231/1000000),(14253/31250)), ((253563/1000000),(2281/3125)), ((546581/1000000),(220/251)), ((36321/50000),1), ((72131/500000),(31657/55000)), ((4949/40000),(527879/1000000)), ((195823/250000),1)]
def cutGroup1 : List Cut := [⟨7,13,true,(195823/250000)⟩, ⟨8,7,true,(124231/1000000)⟩, ⟨9,6,false,(642409/1000000)⟩, ⟨10,6,true,(16401/62500)⟩, ⟨11,8,false,(2281/3125)⟩, ⟨12,8,true,(253563/1000000)⟩, ⟨13,9,true,(546581/1000000)⟩, ⟨14,7,false,(14253/31250)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124231/1000000),(62689/125000)), ((61873/500000),(12911/25000)), ((108913/200000),(872327/1000000)), ((212267/500000),(872327/1000000)), ((429083/1000000),(872327/1000000)), ((266169/500000),(875769/1000000)), ((16401/62500),(642409/1000000)), ((124231/1000000),(14253/31250)), ((253563/1000000),(2281/3125)), ((546581/1000000),(220/251)), ((36321/50000),1), ((72131/500000),(31657/55000)), ((61873/500000),(527879/1000000)), ((195823/250000),1)]
def cutGroup2 : List Cut := [⟨15,4,false,(872327/1000000)⟩, ⟨16,0,true,(124231/1000000)⟩, ⟨17,5,false,(875769/1000000)⟩, ⟨18,12,true,(61873/500000)⟩, ⟨19,1,true,(61873/500000)⟩, ⟨20,3,false,(872327/1000000)⟩, ⟨21,3,true,(212267/500000)⟩, ⟨22,5,true,(266169/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124231/1000000),(501299/1000000)), ((61873/500000),(516087/1000000)), ((545671/1000000),(871939/1000000)), ((212267/500000),(872327/1000000)), ((214611/500000),(872327/1000000)), ((266169/500000),(875769/1000000)), ((16401/62500),(642409/1000000)), ((124231/1000000),(14253/31250)), ((253563/1000000),(2281/3125)), ((546581/1000000),(220/251)), ((728381/1000000),1), ((2283/15625),(31657/55000)), ((61873/500000),(527841/1000000)), ((195823/250000),1)]
def cutGroup3 : List Cut := [⟨0,11,true,(2283/15625)⟩, ⟨1,2,true,(545671/1000000)⟩, ⟨2,0,false,(501299/1000000)⟩, ⟨3,1,false,(516087/1000000)⟩, ⟨4,12,false,(527841/1000000)⟩, ⟨5,4,true,(214611/500000)⟩, ⟨6,2,false,(871939/1000000)⟩, ⟨6,10,true,(728381/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124231/1000000),(501299/1000000)), ((61873/500000),(516087/1000000)), ((545671/1000000),(871939/1000000)), ((212267/500000),(872327/1000000)), ((214611/500000),(872327/1000000)), ((266169/500000),(875769/1000000)), ((262437/1000000),(80249/125000)), ((124299/1000000),(113997/250000)), ((253667/1000000),(729563/1000000)), ((8542/15625),(220/251)), ((728381/1000000),1), ((2283/15625),(31657/55000)), ((61873/500000),(527841/1000000)), ((48963/62500),1)]
def cutGroup4 : List Cut := [⟨7,13,true,(48963/62500)⟩, ⟨8,7,true,(124299/1000000)⟩, ⟨9,6,false,(80249/125000)⟩, ⟨10,6,true,(262437/1000000)⟩, ⟨11,8,false,(729563/1000000)⟩, ⟨12,8,true,(253667/1000000)⟩, ⟨13,9,true,(8542/15625)⟩, ⟨14,7,false,(113997/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124299/1000000),(501299/1000000)), ((15471/125000),(516087/1000000)), ((545671/1000000),(871939/1000000)), ((84909/200000),(871939/1000000)), ((214611/500000),(871939/1000000)), ((532587/1000000),(875701/1000000)), ((262437/1000000),(80249/125000)), ((124299/1000000),(113997/250000)), ((253667/1000000),(729563/1000000)), ((8542/15625),(220/251)), ((728381/1000000),1), ((2283/15625),(31657/55000)), ((15471/125000),(527841/1000000)), ((48963/62500),1)]
def cutGroup5 : List Cut := [⟨15,4,false,(871939/1000000)⟩, ⟨16,0,true,(124299/1000000)⟩, ⟨17,5,false,(875701/1000000)⟩, ⟨18,12,true,(15471/125000)⟩, ⟨19,1,true,(15471/125000)⟩, ⟨20,3,false,(871939/1000000)⟩, ⟨21,3,true,(84909/200000)⟩, ⟨22,5,true,(532587/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124299/1000000),(62633/125000)), ((15471/125000),(515699/1000000)), ((2731/5000),(27241/31250)), ((84909/200000),(871939/1000000)), ((429371/1000000),(871939/1000000)), ((532587/1000000),(875701/1000000)), ((262437/1000000),(80249/125000)), ((124299/1000000),(113997/250000)), ((253667/1000000),(729563/1000000)), ((8542/15625),(220/251)), ((72937/100000),1), ((14701/100000),(31657/55000)), ((15471/125000),(527801/1000000)), ((48963/62500),1)]
def cutGroup6 : List Cut := [⟨0,11,true,(14701/100000)⟩, ⟨1,2,true,(2731/5000)⟩, ⟨2,0,false,(62633/125000)⟩, ⟨3,1,false,(515699/1000000)⟩, ⟨4,12,false,(527801/1000000)⟩, ⟨5,4,true,(429371/1000000)⟩, ⟨6,2,false,(27241/31250)⟩, ⟨6,10,true,(72937/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124299/1000000),(62633/125000)), ((15471/125000),(515699/1000000)), ((2731/5000),(27241/31250)), ((84909/200000),(871939/1000000)), ((429371/1000000),(871939/1000000)), ((532587/1000000),(875701/1000000)), ((262459/1000000),(320869/500000)), ((6217/50000),(91177/200000)), ((253781/1000000),(364597/500000)), ((546803/1000000),(220/251)), ((72937/100000),1), ((14701/100000),(31657/55000)), ((15471/125000),(527801/1000000)), ((48971/62500),1)]
def cutGroup7 : List Cut := [⟨7,13,true,(48971/62500)⟩, ⟨8,7,true,(6217/50000)⟩, ⟨9,6,false,(320869/500000)⟩, ⟨10,6,true,(262459/1000000)⟩, ⟨11,8,false,(364597/500000)⟩, ⟨12,8,true,(253781/1000000)⟩, ⟨13,9,true,(546803/1000000)⟩, ⟨14,7,false,(91177/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨15,4,false,(27241/31250)⟩, ⟨16,0,true,(6217/50000)⟩, ⟨17,5,false,(43783/50000)⟩, ⟨18,12,true,(61891/500000)⟩, ⟨19,1,true,(61891/500000)⟩, ⟨20,3,false,(27241/31250)⟩, ⟨22,5,true,(266367/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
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
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  exact coordinate_bounds p hbox hs hstate62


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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmmpppmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmmpppmpm
