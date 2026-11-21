module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/FS route BoundsRpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmpm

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

open UpperSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (6,0,9) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb15 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,1) false) :: tb8
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht8 (by rfl)
  exact ht15

def seeds : List Endpoint := [⟨159, false, (5983173/13805000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C5

namespace C6
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C6

namespace C7
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [[(-1,[15, 679]), (1,[156, 79]), (-1,[16, 579]), (-1,[56, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    signed_clause hs C5.terms (by simpa [C5.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C6.terms (by
      have h := p.upper_area.1
      norm_num [C6.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 15, 10], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 0, [4, 18, 11], ⟨137, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [20, 16, 19, 18, 0], ⟨356, true, (105997/1000000)⟩⟩, ⟨.polynomial 2, [33, 13, 29, 21, 7], ⟨357, true, (157597/1000000)⟩⟩, ⟨.polynomial 3, [32, 14, 30, 19, 3], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 4, [31, 0, 15], ⟨15, true, (288863/1000000)⟩⟩, ⟨.polynomial 5, [0], ⟨13, true, (288863/1000000)⟩⟩, ⟨.polynomial 6, [20], ⟨134, false, (721/1000)⟩⟩]
def state0 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (288863/1000000)⟩, ⟨15, true, (288863/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨357, true, (157597/1000000)⟩, ⟨356, true, (105997/1000000)⟩, ⟨137, false, (138099/200000)⟩, ⟨357, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [13, 28, 35, 37, 2, 26, 21], ⟨156, true, (13043/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [14, 29, 36, 38, 35, 5, 21], ⟨567, true, (100157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [15, 30, 37, 39, 5, 25, 21], ⟨167, true, (57351/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [15, 21, 6, 37, 42, 33, 32], ⟨347, true, (93909/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [16, 22, 7, 38, 5, 15], ⟨137, false, (23551/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [16, 4, 29, 10, 6, 7], ⟨16, true, (138113/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [17, 5, 30, 11, 16, 14], ⟨569, false, (126889/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [2, 4, 29, 31, 36, 3], ⟨346, true, (19341/200000)⟩⟩]
def state1 : List Endpoint := [⟨346, true, (19341/200000)⟩, ⟨569, false, (126889/200000)⟩, ⟨16, true, (138113/1000000)⟩, ⟨137, false, (23551/40000)⟩, ⟨347, true, (93909/500000)⟩, ⟨167, true, (57351/500000)⟩, ⟨567, true, (100157/1000000)⟩, ⟨156, true, (13043/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [17, 26, 27, 28, 47, 46, 9], ⟨37, true, (304089/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 23, 25, 7, 11, 3, 42], ⟨17, true, (128323/1000000)⟩⟩, ⟨.polynomial 7, [44, 0, 28], ⟨15, true, (314323/1000000)⟩⟩, ⟨.polynomial 8, [35, 33, 8], ⟨137, true, (150351/500000)⟩⟩, ⟨.polynomial 9, [10, 28, 26], ⟨569, true, (286157/1000000)⟩⟩, ⟨.polynomial 10, [14, 35, 4, 37, 8], ⟨36, true, (93659/1000000)⟩⟩, ⟨.polynomial 11, [15, 32, 3, 2, 25], ⟨17, true, (27697/200000)⟩⟩, ⟨.polynomial 12, [1, 50, 7], ⟨34, true, (70841/250000)⟩⟩]
def state2 : List Endpoint := [⟨34, true, (70841/250000)⟩, ⟨17, true, (27697/200000)⟩, ⟨36, true, (93659/1000000)⟩, ⟨569, true, (286157/1000000)⟩, ⟨137, true, (150351/500000)⟩, ⟨15, true, (314323/1000000)⟩, ⟨17, true, (128323/1000000)⟩, ⟨37, true, (304089/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 4, [50, 1, 34], ⟨15, true, (64897/200000)⟩⟩, ⟨.polynomial 5, [0], ⟨13, true, (64897/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [31, 10, 53, 4, 3, 6, 37], ⟨167, true, (60627/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [31, 37, 4, 53, 3, 49, 48], ⟨347, true, (188433/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [32, 38, 5, 54, 2, 31], ⟨137, false, (116751/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [32, 39, 9, 25, 3, 4], ⟨17, true, (145751/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 3, 44, 46, 51, 2], ⟨346, true, (19527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [32, 41, 42, 43, 7, 61, 5], ⟨37, true, (312799/1000000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (312799/1000000)⟩, ⟨346, true, (19527/200000)⟩, ⟨17, true, (145751/1000000)⟩, ⟨137, false, (116751/200000)⟩, ⟨347, true, (188433/1000000)⟩, ⟨167, true, (60627/500000)⟩, ⟨13, true, (64897/200000)⟩, ⟨15, true, (64897/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 7, [58, 2, 42], ⟨15, true, (331751/1000000)⟩⟩, ⟨.polynomial 8, [49, 47, 6], ⟨137, true, (153627/500000)⟩⟩, ⟨.polynomial 10, [8, 48, 2, 50, 5], ⟨36, true, (101527/1000000)⟩⟩, ⟨.polynomial 11, [9, 45, 2, 1, 38], ⟨17, true, (37681/250000)⟩⟩, ⟨.polynomial 12, [1, 63, 5], ⟨34, true, (146081/500000)⟩⟩, ⟨.polynomial 4, [63, 1, 47], ⟨15, true, (84181/250000)⟩⟩, ⟨.polynomial 5, [0], ⟨13, true, (84181/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [44, 8, 66, 4, 3, 5, 50], ⟨167, true, (61727/500000)⟩⟩]
def state4 : List Endpoint := [⟨167, true, (61727/500000)⟩, ⟨13, true, (84181/250000)⟩, ⟨15, true, (84181/250000)⟩, ⟨34, true, (146081/500000)⟩, ⟨17, true, (37681/250000)⟩, ⟨36, true, (101527/1000000)⟩, ⟨137, true, (153627/500000)⟩, ⟨15, true, (331751/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨167, true, (61727/500000)⟩, ⟨13, true, (84181/250000)⟩, ⟨15, true, (84181/250000)⟩, ⟨34, true, (146081/500000)⟩, ⟨17, true, (37681/250000)⟩, ⟨137, true, (153627/500000)⟩, ⟨569, true, (286157/1000000)⟩, ⟨567, true, (100157/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (157597/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 19, 30, 32, 36, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 58, 59, 61, 62, 63, 64, 66, 67, 70] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [12, 18, 4, 30, 3, 27, 26], ⟨347, true, (189673/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [13, 19, 5, 31, 2, 12], ⟨137, false, (58203/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [13, 20, 7, 11, 3, 4], ⟨17, true, (76883/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 3, 25, 26, 29, 2], ⟨346, true, (49061/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 22, 23, 24, 7, 36, 5], ⟨37, true, (320731/1000000)⟩⟩, ⟨.polynomial 7, [35, 2, 23], ⟨15, true, (169883/500000)⟩⟩, ⟨.polynomial 8, [29, 28, 6], ⟨137, true, (154727/500000)⟩⟩, ⟨.polynomial 10, [8, 29, 2, 30, 5], ⟨36, true, (105051/1000000)⟩⟩]
def state5 : List Endpoint := [⟨36, true, (105051/1000000)⟩, ⟨137, true, (154727/500000)⟩, ⟨15, true, (169883/500000)⟩, ⟨37, true, (320731/1000000)⟩, ⟨346, true, (49061/500000)⟩, ⟨17, true, (76883/500000)⟩, ⟨137, false, (58203/100000)⟩, ⟨347, true, (189673/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 11, [9, 26, 2, 1, 19], ⟨17, true, (31137/200000)⟩⟩, ⟨.polynomial 12, [1, 40, 5], ⟨34, true, (296173/1000000)⟩⟩, ⟨.polynomial 4, [40, 1, 28], ⟨15, true, (68337/200000)⟩⟩, ⟨.polynomial 5, [0], ⟨13, true, (68337/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [25, 8, 43, 4, 3, 5, 31], ⟨167, true, (124311/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [25, 31, 4, 43, 3, 40, 39], ⟨347, true, (95119/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [26, 32, 5, 44, 2, 25], ⟨137, false, (581331/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [26, 33, 8, 24, 3, 4], ⟨17, true, (156889/1000000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (156889/1000000)⟩, ⟨137, false, (581331/1000000)⟩, ⟨347, true, (95119/500000)⟩, ⟨167, true, (124311/1000000)⟩, ⟨13, true, (68337/200000)⟩, ⟨15, true, (68337/200000)⟩, ⟨34, true, (296173/1000000)⟩, ⟨17, true, (31137/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 3, 38, 39, 42, 2], ⟨346, true, (98331/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [27, 35, 36, 37, 7, 49, 5], ⟨37, true, (324247/1000000)⟩⟩, ⟨.polynomial 7, [48, 2, 36], ⟨15, true, (342889/1000000)⟩⟩, ⟨.polynomial 8, [42, 41, 6], ⟨137, true, (310311/1000000)⟩⟩, ⟨.polynomial 10, [8, 42, 2, 43, 5], ⟨36, true, (53267/500000)⟩⟩, ⟨.polynomial 11, [9, 39, 2, 1, 32], ⟨17, true, (157649/1000000)⟩⟩, ⟨.polynomial 12, [1, 53, 5], ⟨34, true, (59573/200000)⟩⟩, ⟨.polynomial 4, [53, 1, 41], ⟨15, true, (343649/1000000)⟩⟩]
def state7 : List Endpoint := [⟨15, true, (343649/1000000)⟩, ⟨34, true, (59573/200000)⟩, ⟨17, true, (157649/1000000)⟩, ⟨36, true, (53267/500000)⟩, ⟨137, true, (310311/1000000)⟩, ⟨15, true, (342889/1000000)⟩, ⟨37, true, (324247/1000000)⟩, ⟨346, true, (98331/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 5, [0], ⟨13, true, (343649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [38, 8, 56, 4, 3, 5, 44], ⟨167, true, (31163/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [38, 44, 4, 56, 3, 53, 52], ⟨347, true, (190477/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [39, 45, 5, 57, 2, 38], ⟨137, false, (116211/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [39, 46, 8, 37, 3, 4], ⟨17, true, (158127/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 3, 51, 52, 55, 2], ⟨346, true, (6151/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [40, 48, 49, 50, 7, 62, 5], ⟨37, true, (32571/100000)⟩⟩, ⟨.polynomial 7, [61, 2, 49], ⟨15, true, (344127/1000000)⟩⟩]
def state8 : List Endpoint := [⟨15, true, (344127/1000000)⟩, ⟨37, true, (32571/100000)⟩, ⟨346, true, (6151/62500)⟩, ⟨17, true, (158127/1000000)⟩, ⟨137, false, (116211/200000)⟩, ⟨347, true, (190477/1000000)⟩, ⟨167, true, (31163/250000)⟩, ⟨13, true, (343649/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨15, true, (344127/1000000)⟩, ⟨37, true, (32571/100000)⟩, ⟨346, true, (6151/62500)⟩, ⟨137, false, (116211/200000)⟩, ⟨167, true, (31163/250000)⟩, ⟨13, true, (343649/1000000)⟩, ⟨569, true, (286157/1000000)⟩, ⟨567, true, (100157/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (157597/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 6, 7, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 8, [23, 22, 4], ⟨137, true, (77663/250000)⟩⟩, ⟨.polynomial 10, [6, 23, 2, 24, 4], ⟨36, true, (107133/1000000)⟩⟩, ⟨.polynomial 11, [7, 20, 2, 1, 13], ⟨17, true, (15843/100000)⟩⟩, ⟨.polynomial 12, [1, 34, 5], ⟨34, true, (298549/1000000)⟩⟩, ⟨.polynomial 4, [34, 1, 22], ⟨15, true, (34443/100000)⟩⟩, ⟨.polynomial 5, [0], ⟨13, true, (34443/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [19, 8, 37, 4, 3, 5, 25], ⟨167, true, (31197/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [19, 25, 4, 37, 3, 34, 33], ⟨347, true, (190573/1000000)⟩⟩]
def state9 : List Endpoint := [⟨347, true, (190573/1000000)⟩, ⟨167, true, (31197/250000)⟩, ⟨13, true, (34443/100000)⟩, ⟨15, true, (34443/100000)⟩, ⟨34, true, (298549/1000000)⟩, ⟨17, true, (15843/100000)⟩, ⟨36, true, (107133/1000000)⟩, ⟨137, true, (77663/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [20, 26, 5, 38, 2, 19], ⟨137, false, (116189/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [20, 27, 8, 18, 3, 4], ⟨17, true, (7931/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 3, 32, 33, 36, 2], ⟨346, true, (1969/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [21, 29, 30, 31, 7, 43, 5], ⟨37, true, (326299/1000000)⟩⟩, ⟨.polynomial 7, [42, 2, 30], ⟨15, true, (17231/50000)⟩⟩, ⟨.polynomial 8, [36, 35, 6], ⟨137, true, (77697/250000)⟩⟩, ⟨.polynomial 10, [8, 36, 2, 37, 5], ⟨36, true, (26843/250000)⟩⟩, ⟨.polynomial 11, [9, 33, 2, 1, 26], ⟨17, true, (158741/1000000)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (158741/1000000)⟩, ⟨36, true, (26843/250000)⟩, ⟨137, true, (77697/250000)⟩, ⟨15, true, (17231/50000)⟩, ⟨37, true, (326299/1000000)⟩, ⟨346, true, (1969/20000)⟩, ⟨17, true, (7931/50000)⟩, ⟨137, false, (116189/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [1, 47, 5], ⟨34, true, (149411/500000)⟩⟩, ⟨.polynomial 4, [47, 1, 35], ⟨15, true, (344741/1000000)⟩⟩, ⟨.polynomial 5, [0], ⟨13, true, (344741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [32, 8, 50, 4, 3, 5, 38], ⟨167, true, (62421/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [32, 38, 4, 50, 3, 47, 46], ⟨347, true, (190611/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [33, 39, 5, 51, 2, 32], ⟨137, false, (580901/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [33, 40, 8, 31, 3, 4], ⟨17, true, (158817/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 3, 45, 46, 49, 2], ⟨346, true, (98463/1000000)⟩⟩]
def state11 : List Endpoint := [⟨346, true, (98463/1000000)⟩, ⟨17, true, (158817/1000000)⟩, ⟨137, false, (580901/1000000)⟩, ⟨347, true, (190611/1000000)⟩, ⟨167, true, (62421/500000)⟩, ⟨13, true, (344741/1000000)⟩, ⟨15, true, (344741/1000000)⟩, ⟨34, true, (149411/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [34, 42, 43, 44, 7, 56, 5], ⟨37, true, (163267/500000)⟩⟩, ⟨.polynomial 7, [55, 2, 43], ⟨15, true, (344817/1000000)⟩⟩, ⟨.polynomial 8, [49, 48, 6], ⟨137, true, (155421/500000)⟩⟩, ⟨.polynomial 10, [8, 49, 2, 50, 5], ⟨36, true, (26867/250000)⟩⟩, ⟨.polynomial 11, [9, 46, 2, 1, 39], ⟨17, true, (31773/200000)⟩⟩, ⟨.polynomial 12, [1, 60, 5], ⟨34, true, (298931/1000000)⟩⟩, ⟨.polynomial 4, [60, 1, 48], ⟨15, true, (68973/200000)⟩⟩, ⟨.polynomial 5, [0], ⟨13, true, (68973/200000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (68973/200000)⟩, ⟨15, true, (68973/200000)⟩, ⟨34, true, (298931/1000000)⟩, ⟨17, true, (31773/200000)⟩, ⟨36, true, (26867/250000)⟩, ⟨137, true, (155421/500000)⟩, ⟨15, true, (344817/1000000)⟩, ⟨37, true, (163267/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [45, 8, 63, 4, 3, 5, 51], ⟨167, true, (1951/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [45, 51, 4, 63, 3, 60, 59], ⟨347, true, (190627/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [46, 52, 5, 64, 2, 45], ⟨137, false, (580883/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [46, 53, 8, 44, 3, 4], ⟨17, true, (31779/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 3, 58, 59, 62, 2], ⟨346, true, (98469/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [47, 55, 56, 57, 7, 69, 5], ⟨37, true, (81657/250000)⟩⟩, ⟨.polynomial 7, [68, 2, 56], ⟨15, true, (68979/200000)⟩⟩, ⟨.polynomial 8, [62, 61, 6], ⟨137, true, (19429/62500)⟩⟩]
def state13 : List Endpoint := [⟨137, true, (19429/62500)⟩, ⟨15, true, (68979/200000)⟩, ⟨37, true, (81657/250000)⟩, ⟨346, true, (98469/1000000)⟩, ⟨17, true, (31779/200000)⟩, ⟨137, false, (580883/1000000)⟩, ⟨347, true, (190627/1000000)⟩, ⟨167, true, (1951/15625)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨137, true, (19429/62500)⟩, ⟨15, true, (68979/200000)⟩, ⟨37, true, (81657/250000)⟩, ⟨346, true, (98469/1000000)⟩, ⟨137, false, (580883/1000000)⟩, ⟨13, true, (68973/200000)⟩, ⟨569, true, (286157/1000000)⟩, ⟨567, true, (100157/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (157597/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 5, 8, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 10, [5, 22, 2, 23, 4], ⟨36, true, (53753/500000)⟩⟩, ⟨.polynomial 11, [6, 19, 2, 1, 12], ⟨17, true, (79457/500000)⟩⟩, ⟨.polynomial 12, [1, 33, 5], ⟨34, true, (11959/40000)⟩⟩, ⟨.polynomial 4, [33, 1, 21], ⟨15, true, (172457/500000)⟩⟩, ⟨.polynomial 5, [0], ⟨13, true, (172457/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [18, 8, 36, 4, 1, 29, 26], ⟨156, true, (83179/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [19, 9, 37, 5, 4, 6, 25], ⟨167, true, (15609/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [19, 25, 5, 37, 4, 34, 33], ⟨347, true, (190633/1000000)⟩⟩]
def state14 : List Endpoint := [⟨347, true, (190633/1000000)⟩, ⟨167, true, (15609/125000)⟩, ⟨156, true, (83179/250000)⟩, ⟨13, true, (172457/500000)⟩, ⟨15, true, (172457/500000)⟩, ⟨34, true, (11959/40000)⟩, ⟨17, true, (79457/500000)⟩, ⟨36, true, (53753/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [20, 26, 6, 38, 3, 19], ⟨137, false, (145219/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [20, 27, 9, 18, 4, 5], ⟨17, true, (79463/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 3, 32, 33, 36, 2], ⟨346, true, (98471/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [2, 4, 33, 34, 35, 20], ⟨356, true, (136343/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [3, 5, 34, 35, 39, 33, 32], ⟨456, true, (129337/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 31, 32, 33, 10, 45, 8], ⟨37, true, (163333/500000)⟩⟩, ⟨.polynomial 7, [44, 4, 32], ⟨15, true, (172463/500000)⟩⟩, ⟨.polynomial 13, [26, 3, 38], ⟨156, false, (40447/62500)⟩⟩]
def state15 : List Endpoint := [⟨156, false, (40447/62500)⟩, ⟨15, true, (172463/500000)⟩, ⟨37, true, (163333/500000)⟩, ⟨456, true, (129337/1000000)⟩, ⟨356, true, (136343/1000000)⟩, ⟨346, true, (98471/1000000)⟩, ⟨17, true, (79463/500000)⟩, ⟨137, false, (145219/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 8, [39, 38, 9], ⟨137, true, (38859/125000)⟩⟩, ⟨.polynomial 10, [12, 39, 3, 40, 8], ⟨36, true, (107521/1000000)⟩⟩, ⟨.polynomial 14, [50, 39, 3, 45, 29], ⟨45, true, (183701/1000000)⟩⟩, ⟨.polynomial 15, [14, 13, 4, 42, 30], ⟨16, true, (167527/1000000)⟩⟩, ⟨.polynomial 11, [15, 38, 5, 3, 31], ⟨17, true, (79467/500000)⟩⟩, ⟨.polynomial 16, [2, 44, 8, 16, 52, 45, 29], ⟨56, true, (35017/200000)⟩⟩, ⟨.polynomial 17, [7, 36, 2, 38, 0, 37, 6], ⟨79, true, (98803/1000000)⟩⟩, ⟨.polynomial 4, [53, 2, 41], ⟨15, true, (172467/500000)⟩⟩]
def state16 : List Endpoint := [⟨15, true, (172467/500000)⟩, ⟨79, true, (98803/1000000)⟩, ⟨56, true, (35017/200000)⟩, ⟨17, true, (79467/500000)⟩, ⟨16, true, (167527/1000000)⟩, ⟨45, true, (183701/1000000)⟩, ⟨36, true, (107521/1000000)⟩, ⟨137, true, (38859/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨15, true, (172467/500000)⟩, ⟨79, true, (98803/1000000)⟩, ⟨36, true, (107521/1000000)⟩, ⟨137, true, (38859/125000)⟩, ⟨356, true, (136343/1000000)⟩, ⟨346, true, (98471/1000000)⟩, ⟨569, true, (286157/1000000)⟩, ⟨567, true, (100157/1000000)⟩, ⟨357, true, (157597/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 6, 7, 12, 13, 30, 31, 33, 35, 37, 40, 41, 42, 43, 45, 46, 47, 48, 49, 52, 53, 54, 55] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 18, [22, 1, 11], ⟨59, true, (284803/1000000)⟩⟩, ⟨.polynomial 5, [1], ⟨13, true, (172467/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [12, 7, 25, 4, 2, 20, 17], ⟨156, true, (166359/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [12, 0, 20, 7, 1, 3], ⟨16, true, (10471/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [13, 17, 7, 12, 2, 4], ⟨17, true, (158939/1000000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (158939/1000000)⟩, ⟨16, true, (10471/62500)⟩, ⟨156, true, (166359/500000)⟩, ⟨13, true, (172467/500000)⟩, ⟨59, true, (284803/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-172467/500000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-284803/1000000),[])]
def factor2 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-172467/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-286157/1000000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-10471/62500),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-279/1000),[])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-158939/1000000),[])]
def factor10 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-100157/1000000),[])]
def factor12 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-136343/1000000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-157597/1000000),[])]
def factor14 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation17
def factor17 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation18
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation18
def factor18 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor19 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-166359/500000),[])]
def factor20 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state17, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (172467/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((172467/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (284803/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((284803/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (172467/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((172467/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (286157/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((286157/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (10471/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((10471/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (158939/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((158939/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (100157/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((100157/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (136343/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((136343/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (157597/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((157597/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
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
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation17.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation17.rel.index facts true).getD [] = (CoordinateRelation17.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.rel.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation18.terms (by simpa [CoordinateRelation18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨156, true, (166359/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((166359/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(558181/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((129261/250000),(220/251)), ((4839/20000),(184509/250000)), ((31/251),(60089/100000)), ((211077/1000000),(161721/250000)), ((4401/8000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(110003/200000)), ((691201/1000000),1)]

def box0 : Box := [((31/251),(120739/250000)), ((31/251),(31657/55000)), ((229043/500000),(220/251)), ((23343/55000),(220/251)), ((229043/500000),(220/251)), ((129261/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((640551/1000000),1), ((31/251),(31657/55000)), ((31/251),(13789/25000)), ((285973/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(120739/250000)⟩, ⟨0,2,true,(229043/500000)⟩, ⟨0,5,true,(129261/250000)⟩, ⟨1,4,true,(11211/25000)⟩, ⟨1,12,false,(13789/25000)⟩, ⟨1,13,true,(285973/500000)⟩, ⟨2,4,true,(229043/500000)⟩, ⟨3,10,true,(640551/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(120739/250000)), ((31/251),(558181/1000000)), ((229043/500000),(220/251)), ((23343/55000),(220/251)), ((523537/1000000),(220/251)), ((129261/250000),(220/251)), ((111247/500000),(220/251)), ((31/251),(154993/250000)), ((211077/1000000),(220/251)), ((370523/1000000),(220/251)), ((640551/1000000),1), ((31/251),(31657/55000)), ((31/251),(110003/200000)), ((691201/1000000),1)]
def cutGroup1 : List Cut := [⟨4,4,true,(523537/1000000)⟩, ⟨5,13,true,(691201/1000000)⟩, ⟨6,7,false,(154993/250000)⟩, ⟨6,12,false,(110003/200000)⟩, ⟨7,6,true,(111247/500000)⟩, ⟨8,1,false,(558181/1000000)⟩, ⟨8,9,true,(370523/1000000)⟩, ⟨9,8,true,(211077/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(470329/1000000)), ((31/251),(558181/1000000)), ((523537/1000000),(220/251)), ((23343/55000),(220/251)), ((523537/1000000),(220/251)), ((129261/250000),(220/251)), ((228391/1000000),(92519/125000)), ((31/251),(154993/250000)), ((211077/1000000),(161721/250000)), ((108691/200000),(220/251)), ((640551/1000000),1), ((31/251),(31657/55000)), ((31/251),(110003/200000)), ((691201/1000000),1)]
def cutGroup2 : List Cut := [⟨10,6,true,(228391/1000000)⟩, ⟨11,8,false,(844623/1000000)⟩, ⟨12,6,false,(92519/125000)⟩, ⟨13,8,false,(359449/500000)⟩, ⟨14,9,true,(108691/200000)⟩, ⟨15,8,false,(161721/250000)⟩, ⟨16,2,true,(523537/1000000)⟩, ⟨17,0,false,(470329/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨17,4,true,(529671/1000000)⟩, ⟨18,2,true,(529671/1000000)⟩, ⟨3,10,true,(702049/1000000)⟩, ⟨19,7,false,(150297/250000)⟩, ⟨10,6,true,(4839/20000)⟩, ⟨20,6,false,(184509/250000)⟩, ⟨14,9,true,(4401/8000)⟩, ⟨19,7,false,(60089/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state17, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHP hEHQ hAFP hAFQ hAEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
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
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  exact coordinate_bounds p hs hstate17


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (6,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-141541261449/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((3318057059/275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-73848401/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-5692159831/2008000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1880142314141/110440000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((58525607140749/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,7,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (6,0,9) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht7 (by rfl)
  exact ht15

def seeds : List Endpoint := [⟨159, false, (22819671/62750000)⟩, ⟨145, false, (35399909/62750000)⟩, ⟨137, false, (2557538544621181/3937562500000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (27350091/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (22819671/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((22819671/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (35399909/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((35399909/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (2557538544621181/3937562500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((2557538544621181/3937562500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (27350091/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-27350091/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C5

namespace C6
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    signed_clause hs C5.terms (by simpa [C5.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 15, 10], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [19, 15, 18, 17, 3], ⟨356, true, (28171/250000)⟩⟩, ⟨.polynomial 2, [30, 12, 26, 20, 7], ⟨357, true, (172429/1000000)⟩⟩, ⟨.polynomial 3, [29, 13, 27, 18, 2], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 4, [28, 0, 14], ⟨15, true, (288863/1000000)⟩⟩, ⟨.polynomial 5, [0], ⟨13, true, (288863/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [12, 25, 31, 33, 1, 24, 19], ⟨156, true, (10213/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [13, 26, 32, 34, 31, 4, 19], ⟨567, true, (101939/1000000)⟩⟩]
def state0 : List Endpoint := [⟨567, true, (101939/1000000)⟩, ⟨156, true, (10213/31250)⟩, ⟨13, true, (288863/1000000)⟩, ⟨15, true, (288863/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨356, true, (28171/250000)⟩, ⟨357, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [14, 27, 33, 35, 4, 23, 19], ⟨167, true, (115043/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [14, 19, 5, 33, 38, 30, 29], ⟨347, true, (94989/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [15, 20, 6, 34, 4, 14], ⟨137, false, (23551/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [15, 4, 27, 9, 5, 6], ⟨16, true, (138357/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [16, 5, 28, 10, 15, 12], ⟨569, false, (1947/3125)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [2, 4, 27, 29, 33, 3], ⟨346, true, (98853/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [3, 5, 28, 30, 32, 11], ⟨356, true, (17107/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 22, 23, 7, 10, 3, 38], ⟨17, true, (64503/500000)⟩⟩]
def state1 : List Endpoint := [⟨17, true, (64503/500000)⟩, ⟨356, true, (17107/125000)⟩, ⟨346, true, (98853/1000000)⟩, ⟨569, false, (1947/3125)⟩, ⟨16, true, (138357/1000000)⟩, ⟨137, false, (23551/40000)⟩, ⟨347, true, (94989/500000)⟩, ⟨167, true, (115043/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 6, [40, 0, 26], ⟨15, true, (157503/500000)⟩⟩, ⟨.polynomial 7, [33, 31, 8], ⟨137, true, (301043/1000000)⟩⟩, ⟨.polynomial 8, [10, 26, 25], ⟨569, true, (287939/1000000)⟩⟩, ⟨.polynomial 9, [47, 35, 13, 4, 23], ⟨36, true, (101303/1000000)⟩⟩, ⟨.polynomial 10, [14, 30, 3, 2, 24], ⟨17, true, (69421/500000)⟩⟩, ⟨.polynomial 11, [1, 46, 7], ⟨34, true, (73289/250000)⟩⟩, ⟨.polynomial 4, [46, 1, 32], ⟨15, true, (162421/500000)⟩⟩, ⟨.polynomial 5, [0], ⟨13, true, (162421/500000)⟩⟩]
def state2 : List Endpoint := [⟨13, true, (162421/500000)⟩, ⟨15, true, (162421/500000)⟩, ⟨34, true, (73289/250000)⟩, ⟨17, true, (69421/500000)⟩, ⟨36, true, (101303/1000000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨137, true, (301043/1000000)⟩, ⟨15, true, (157503/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [30, 10, 49, 4, 3, 6, 35], ⟨167, true, (60949/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [30, 35, 4, 49, 3, 46, 45], ⟨347, true, (7657/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [31, 36, 5, 50, 2, 30], ⟨137, false, (116741/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [31, 37, 9, 24, 3, 4], ⟨17, true, (73019/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 3, 42, 44, 48, 2], ⟨346, true, (99943/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [2, 4, 43, 45, 47, 26], ⟨356, true, (27609/200000)⟩⟩, ⟨.polynomial 6, [54, 2, 40], ⟨15, true, (166019/500000)⟩⟩, ⟨.polynomial 7, [47, 45, 6], ⟨137, true, (153949/500000)⟩⟩]
def state3 : List Endpoint := [⟨137, true, (153949/500000)⟩, ⟨15, true, (166019/500000)⟩, ⟨356, true, (27609/200000)⟩, ⟨346, true, (99943/1000000)⟩, ⟨17, true, (73019/500000)⟩, ⟨137, false, (116741/200000)⟩, ⟨347, true, (7657/40000)⟩, ⟨167, true, (60949/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨137, true, (153949/500000)⟩, ⟨15, true, (166019/500000)⟩, ⟨356, true, (27609/200000)⟩, ⟨346, true, (99943/1000000)⟩, ⟨13, true, (162421/500000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (35399909/62750000)⟩, ⟨135, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (27350091/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 8, 13, 29, 33, 36, 37, 38, 41, 42, 43, 44, 45, 46, 48, 50, 52, 53, 54, 56, 57, 60] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 9, [24, 17, 4, 2, 8], ⟨36, true, (53681/500000)⟩⟩, ⟨.polynomial 10, [5, 13, 2, 1, 9], ⟨17, true, (75553/500000)⟩⟩, ⟨.polynomial 11, [1, 25, 5], ⟨34, true, (60061/200000)⟩⟩, ⟨.polynomial 4, [25, 1, 15], ⟨15, true, (168553/500000)⟩⟩, ⟨.polynomial 5, [0], ⟨13, true, (168553/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [15, 8, 28, 4, 3, 5, 18], ⟨167, true, (124213/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [15, 18, 4, 28, 3, 26, 25], ⟨347, true, (12027/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [16, 19, 5, 29, 2, 15], ⟨137, false, (581977/1000000)⟩⟩]
def state4 : List Endpoint := [⟨137, false, (581977/1000000)⟩, ⟨347, true, (12027/62500)⟩, ⟨167, true, (124213/1000000)⟩, ⟨13, true, (168553/500000)⟩, ⟨15, true, (168553/500000)⟩, ⟨34, true, (60061/200000)⟩, ⟨17, true, (75553/500000)⟩, ⟨36, true, (53681/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [16, 20, 8, 14, 3, 4], ⟨17, true, (38547/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 3, 25, 26, 28, 2], ⟨346, true, (251/2500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [2, 4, 26, 27, 28, 16], ⟨356, true, (27691/200000)⟩⟩, ⟨.polynomial 6, [33, 2, 23], ⟨15, true, (85047/250000)⟩⟩, ⟨.polynomial 7, [29, 28, 6], ⟨137, true, (310213/1000000)⟩⟩, ⟨.polynomial 9, [37, 30, 8, 2, 21], ⟨36, true, (109451/1000000)⟩⟩, ⟨.polynomial 10, [9, 26, 2, 1, 22], ⟨17, true, (156169/1000000)⟩⟩, ⟨.polynomial 11, [1, 38, 5], ⟨34, true, (302851/1000000)⟩⟩]
def state5 : List Endpoint := [⟨34, true, (302851/1000000)⟩, ⟨17, true, (156169/1000000)⟩, ⟨36, true, (109451/1000000)⟩, ⟨137, true, (310213/1000000)⟩, ⟨15, true, (85047/250000)⟩, ⟨356, true, (27691/200000)⟩, ⟨346, true, (251/2500)⟩, ⟨17, true, (38547/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 4, [38, 1, 28], ⟨15, true, (342169/1000000)⟩⟩, ⟨.polynomial 5, [0], ⟨13, true, (342169/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [28, 8, 41, 4, 3, 5, 31], ⟨167, true, (125121/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [28, 31, 4, 41, 3, 39, 38], ⟨347, true, (192791/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [29, 32, 5, 42, 2, 28], ⟨137, false, (581263/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [29, 33, 8, 27, 3, 4], ⟨17, true, (157407/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 3, 38, 39, 41, 2], ⟨346, true, (100581/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [2, 4, 39, 40, 41, 29], ⟨356, true, (1109/8000)⟩⟩]
def state6 : List Endpoint := [⟨356, true, (1109/8000)⟩, ⟨346, true, (100581/1000000)⟩, ⟨17, true, (157407/1000000)⟩, ⟨137, false, (581263/1000000)⟩, ⟨347, true, (192791/1000000)⟩, ⟨167, true, (125121/1000000)⟩, ⟨13, true, (342169/1000000)⟩, ⟨15, true, (342169/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 6, [46, 2, 36], ⟨15, true, (343407/1000000)⟩⟩, ⟨.polynomial 7, [42, 41, 6], ⟨137, true, (311121/1000000)⟩⟩, ⟨.polynomial 9, [50, 43, 8, 2, 34], ⟨36, true, (110317/1000000)⟩⟩, ⟨.polynomial 10, [9, 39, 2, 1, 35], ⟨17, true, (158201/1000000)⟩⟩, ⟨.polynomial 11, [1, 51, 5], ⟨34, true, (151949/500000)⟩⟩, ⟨.polynomial 4, [51, 1, 41], ⟨15, true, (344201/1000000)⟩⟩, ⟨.polynomial 5, [0], ⟨13, true, (344201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [41, 8, 54, 4, 3, 5, 44], ⟨167, true, (31371/250000)⟩⟩]
def state7 : List Endpoint := [⟨167, true, (31371/250000)⟩, ⟨13, true, (344201/1000000)⟩, ⟨15, true, (344201/1000000)⟩, ⟨34, true, (151949/500000)⟩, ⟨17, true, (158201/1000000)⟩, ⟨36, true, (110317/1000000)⟩, ⟨137, true, (311121/1000000)⟩, ⟨15, true, (343407/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [41, 44, 4, 54, 3, 52, 51], ⟨347, true, (192939/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [42, 45, 5, 55, 2, 41], ⟨137, false, (580977/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [42, 46, 8, 40, 3, 4], ⟨17, true, (158699/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 3, 51, 52, 54, 2], ⟨346, true, (50327/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [43, 48, 49, 50, 7, 60, 5], ⟨37, true, (347761/1000000)⟩⟩, ⟨.polynomial 6, [59, 2, 49], ⟨15, true, (344699/1000000)⟩⟩, ⟨.polynomial 7, [55, 54, 6], ⟨137, true, (77871/250000)⟩⟩, ⟨.polynomial 12, [8, 55, 2, 56, 5], ⟨36, true, (22153/200000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (22153/200000)⟩, ⟨137, true, (77871/250000)⟩, ⟨15, true, (344699/1000000)⟩, ⟨37, true, (347761/1000000)⟩, ⟨346, true, (50327/500000)⟩, ⟨17, true, (158699/1000000)⟩, ⟨137, false, (580977/1000000)⟩, ⟨347, true, (192939/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨36, true, (22153/200000)⟩, ⟨137, true, (77871/250000)⟩, ⟨15, true, (344699/1000000)⟩, ⟨346, true, (50327/500000)⟩, ⟨13, true, (344201/1000000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (35399909/62750000)⟩, ⟨135, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (27350091/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 9, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 10, [4, 12, 2, 1, 8], ⟨17, true, (79509/500000)⟩⟩, ⟨.polynomial 11, [1, 24, 4], ⟨34, true, (304419/1000000)⟩⟩, ⟨.polynomial 4, [24, 1, 14], ⟨15, true, (172509/500000)⟩⟩, ⟨.polynomial 5, [0], ⟨13, true, (172509/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [14, 7, 27, 4, 3, 5, 17], ⟨167, true, (125631/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [14, 17, 4, 27, 3, 25, 24], ⟨347, true, (48253/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [15, 18, 5, 28, 2, 14], ⟨137, false, (290431/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [15, 19, 8, 13, 3, 4], ⟨17, true, (79609/500000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (79609/500000)⟩, ⟨137, false, (290431/500000)⟩, ⟨347, true, (48253/250000)⟩, ⟨167, true, (125631/1000000)⟩, ⟨13, true, (172509/500000)⟩, ⟨15, true, (172509/500000)⟩, ⟨34, true, (304419/1000000)⟩, ⟨17, true, (79509/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 3, 24, 25, 27, 2], ⟨346, true, (50343/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [16, 21, 22, 23, 7, 33, 5], ⟨37, true, (69649/200000)⟩⟩, ⟨.polynomial 6, [32, 2, 22], ⟨15, true, (172609/500000)⟩⟩, ⟨.polynomial 7, [28, 27, 6], ⟨137, true, (311631/1000000)⟩⟩, ⟨.polynomial 12, [8, 28, 2, 29, 5], ⟨36, true, (27749/250000)⟩⟩, ⟨.polynomial 10, [9, 25, 2, 1, 21], ⟨17, true, (159347/1000000)⟩⟩, ⟨.polynomial 11, [1, 37, 5], ⟨34, true, (152341/500000)⟩⟩, ⟨.polynomial 4, [37, 1, 27], ⟨15, true, (345347/1000000)⟩⟩]
def state10 : List Endpoint := [⟨15, true, (345347/1000000)⟩, ⟨34, true, (152341/500000)⟩, ⟨17, true, (159347/1000000)⟩, ⟨36, true, (27749/250000)⟩, ⟨137, true, (311631/1000000)⟩, ⟨15, true, (172609/500000)⟩, ⟨37, true, (69649/200000)⟩, ⟨346, true, (50343/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [0], ⟨13, true, (345347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [27, 8, 40, 4, 3, 5, 30], ⟨167, true, (12569/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [27, 30, 4, 40, 3, 38, 37], ⟨347, true, (193049/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [28, 31, 5, 41, 2, 27], ⟨137, false, (116163/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [28, 32, 8, 26, 3, 4], ⟨17, true, (39857/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 3, 37, 38, 40, 2], ⟨346, true, (1007/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [29, 34, 35, 36, 7, 46, 5], ⟨37, true, (13939/40000)⟩⟩, ⟨.polynomial 6, [45, 2, 35], ⟨15, true, (86357/250000)⟩⟩]
def state11 : List Endpoint := [⟨15, true, (86357/250000)⟩, ⟨37, true, (13939/40000)⟩, ⟨346, true, (1007/10000)⟩, ⟨17, true, (39857/250000)⟩, ⟨137, false, (116163/200000)⟩, ⟨347, true, (193049/1000000)⟩, ⟨167, true, (12569/100000)⟩, ⟨13, true, (345347/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 7, [41, 40, 6], ⟨137, true, (31169/100000)⟩⟩, ⟨.polynomial 12, [8, 41, 2, 42, 5], ⟨36, true, (55547/500000)⟩⟩, ⟨.polynomial 10, [9, 38, 2, 1, 34], ⟨17, true, (3987/25000)⟩⟩, ⟨.polynomial 11, [1, 50, 5], ⟨34, true, (152397/500000)⟩⟩, ⟨.polynomial 4, [50, 1, 40], ⟨15, true, (8637/25000)⟩⟩, ⟨.polynomial 5, [0], ⟨13, true, (8637/25000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [40, 8, 53, 4, 3, 5, 43], ⟨167, true, (62857/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [40, 43, 4, 53, 3, 51, 50], ⟨347, true, (38613/200000)⟩⟩]
def state12 : List Endpoint := [⟨347, true, (38613/200000)⟩, ⟨167, true, (62857/500000)⟩, ⟨13, true, (8637/25000)⟩, ⟨15, true, (8637/25000)⟩, ⟨34, true, (152397/500000)⟩, ⟨17, true, (3987/25000)⟩, ⟨36, true, (55547/500000)⟩, ⟨137, true, (31169/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [41, 44, 5, 54, 2, 40], ⟨137, false, (580797/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [41, 45, 8, 39, 3, 4], ⟨17, true, (159513/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 3, 50, 51, 53, 2], ⟨346, true, (50353/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [42, 47, 48, 49, 7, 59, 5], ⟨37, true, (87143/250000)⟩⟩, ⟨.polynomial 6, [58, 2, 48], ⟨15, true, (345513/1000000)⟩⟩, ⟨.polynomial 7, [54, 53, 6], ⟨137, true, (155857/500000)⟩⟩, ⟨.polynomial 12, [8, 54, 2, 55, 5], ⟨36, true, (55567/500000)⟩⟩, ⟨.polynomial 10, [9, 51, 2, 1, 47], ⟨17, true, (79767/500000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (79767/500000)⟩, ⟨36, true, (55567/500000)⟩, ⟨137, true, (155857/500000)⟩, ⟨15, true, (345513/1000000)⟩, ⟨37, true, (87143/250000)⟩, ⟨346, true, (50353/500000)⟩, ⟨17, true, (159513/1000000)⟩, ⟨137, false, (580797/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨17, true, (79767/500000)⟩, ⟨36, true, (55567/500000)⟩, ⟨137, true, (155857/500000)⟩, ⟨346, true, (50353/500000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨145, false, (35399909/62750000)⟩, ⟨135, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (27350091/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 5, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 11, [1, 22, 3], ⟨34, true, (7621/25000)⟩⟩, ⟨.polynomial 4, [22, 1, 12], ⟨15, true, (172767/500000)⟩⟩, ⟨.polynomial 5, [0], ⟨13, true, (172767/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [12, 6, 25, 4, 3, 5, 15], ⟨167, true, (125723/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [12, 15, 4, 25, 3, 23, 22], ⟨347, true, (193071/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [13, 16, 5, 26, 2, 12], ⟨137, false, (580789/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [13, 17, 8, 11, 3, 4], ⟨17, true, (159547/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 3, 22, 23, 25, 2], ⟨346, true, (25177/250000)⟩⟩]
def state14 : List Endpoint := [⟨346, true, (25177/250000)⟩, ⟨17, true, (159547/1000000)⟩, ⟨137, false, (580789/1000000)⟩, ⟨347, true, (193071/1000000)⟩, ⟨167, true, (125723/1000000)⟩, ⟨13, true, (172767/500000)⟩, ⟨15, true, (172767/500000)⟩, ⟨34, true, (7621/25000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 19, 20, 21, 7, 31, 5], ⟨37, true, (87153/250000)⟩⟩, ⟨.polynomial 6, [30, 2, 20], ⟨15, true, (345547/1000000)⟩⟩, ⟨.polynomial 7, [26, 25, 6], ⟨137, true, (311723/1000000)⟩⟩, ⟨.polynomial 12, [8, 26, 2, 27, 5], ⟨36, true, (111151/1000000)⟩⟩, ⟨.polynomial 10, [9, 23, 2, 1, 19], ⟨17, true, (31911/200000)⟩⟩, ⟨.polynomial 4, [34, 0, 24], ⟨15, true, (69111/200000)⟩⟩, ⟨.polynomial 5, [0], ⟨13, true, (69111/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [24, 7, 37, 3, 1, 32, 29], ⟨156, true, (333817/1000000)⟩⟩]
def state15 : List Endpoint := [⟨156, true, (333817/1000000)⟩, ⟨13, true, (69111/200000)⟩, ⟨15, true, (69111/200000)⟩, ⟨17, true, (31911/200000)⟩, ⟨36, true, (111151/1000000)⟩, ⟨137, true, (311723/1000000)⟩, ⟨15, true, (345547/1000000)⟩, ⟨37, true, (87153/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [25, 8, 38, 4, 3, 5, 28], ⟨167, true, (125727/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [25, 28, 4, 38, 2, 24], ⟨137, false, (290393/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [25, 29, 7, 23, 3, 4], ⟨17, true, (3989/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [1, 2, 34, 35, 36, 24], ⟨356, true, (138739/1000000)⟩⟩]
def state16 : List Endpoint := [⟨356, true, (138739/1000000)⟩, ⟨17, true, (3989/25000)⟩, ⟨137, false, (290393/500000)⟩, ⟨167, true, (125727/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-69111/200000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-287939/1000000),[])]
def factor3 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-333817/1000000),[])]
def factor4 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-3989/25000),[])]
def factor5 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-138739/1000000),[])]
def factor7 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state16, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (69111/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((69111/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (287939/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((287939/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (333817/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((333817/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (3989/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((3989/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (138739/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((138739/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(558181/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((64719/125000),(220/251)), ((121033/500000),(184439/250000)), ((31/251),(149899/250000)), ((105951/500000),(161721/250000)), ((4403/8000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(273991/500000)), ((691809/1000000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(558181/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((64719/125000),(220/251)), ((121033/500000),(184439/250000)), ((31/251),(149909/250000)), ((105951/500000),(161721/250000)), ((4403/8000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(273991/500000)), ((691809/1000000),1)]
def cutGroup0 : List Cut := [⟨0,5,true,(64719/125000)⟩, ⟨1,13,true,(691809/1000000)⟩, ⟨2,12,false,(273991/500000)⟩, ⟨3,7,false,(149909/250000)⟩, ⟨4,8,true,(105951/500000)⟩, ⟨5,6,true,(121033/500000)⟩, ⟨6,6,false,(184439/250000)⟩, ⟨7,9,true,(4403/8000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨3,7,false,(149899/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state16, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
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
  exact coordinate_bounds p hbox hs hstate16


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHP hEHQ hAFP hAFQ hAEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmpm
