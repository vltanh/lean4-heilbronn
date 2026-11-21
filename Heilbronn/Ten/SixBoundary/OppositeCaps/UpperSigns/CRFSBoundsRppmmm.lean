module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the CR/FS route BoundsRppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.BoundsRppmmm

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

open UpperSigns.CR_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (7,2,1) false, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,2,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht0 (by rfl)
  let tb10 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,4) false) :: tb8
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  exact ht10

def seeds : List Endpoint := [⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(-1,[346, 379]), (1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(1,[134, 479]), (-1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [[(-1,[367, 149]), (-1,[679, 134]), (1,[379, 146]), (-1,[369, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 6 9 3 4 1 7
def clause : Clause := [[(-1,[134, 679]), (-1,[147, 369]), (1,[137, 469]), (-1,[347, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C14

namespace C15
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    signed_clause hs C14.terms (by simpa [C14.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C15.terms (by
      have h := p.upper_area.1
      norm_num [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 23, 19], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [4, 24, 18], ⟨469, false, (65333/100000)⟩⟩, ⟨.polynomial 2, [5, 18, 13], ⟨347, false, (65333/100000)⟩⟩, ⟨.polynomial 3, [34, 24, 32, 27, 4], ⟨234, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [27, 20, 24, 22, 1], ⟨369, true, (112027/1000000)⟩⟩, ⟨.polynomial 5, [1, 18, 32, 25, 9], ⟨249, true, (69461/200000)⟩⟩, ⟨.polynomial 6, [28, 19, 26, 20, 10], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [41, 20, 39, 31, 7], ⟨14, true, (106073/1000000)⟩⟩]
def state0 : List Endpoint := [⟨14, true, (106073/1000000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨249, true, (69461/200000)⟩, ⟨369, true, (112027/1000000)⟩, ⟨234, true, (106073/1000000)⟩, ⟨347, false, (65333/100000)⟩, ⟨469, false, (65333/100000)⟩, ⟨146, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [42, 21, 40, 32, 13], ⟨139, true, (243/2500)⟩⟩, ⟨.polynomial 8, [29, 19, 0, 24, 11], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 9, [28, 0, 16, 34, 5, 24, 9], ⟨379, true, (121721/1000000)⟩⟩, ⟨.polynomial 10, [35, 17, 1, 29, 2, 23, 14], ⟨167, true, (49247/500000)⟩⟩, ⟨.polynomial 11, [36, 18, 26, 7, 34, 19, 10], ⟨137, true, (154451/1000000)⟩⟩, ⟨.polynomial 12, [16, 2, 6], ⟨347, false, (61437/100000)⟩⟩, ⟨.polynomial 13, [26, 7, 20], ⟨469, true, (289239/1000000)⟩⟩, ⟨.polynomial 14, [11], ⟨123, true, (106073/1000000)⟩⟩]
def state1 : List Endpoint := [⟨123, true, (106073/1000000)⟩, ⟨469, true, (289239/1000000)⟩, ⟨347, false, (61437/100000)⟩, ⟨137, true, (154451/1000000)⟩, ⟨167, true, (49247/500000)⟩, ⟨379, true, (121721/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨139, true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [40], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [21, 31, 4, 39, 37, 7], ⟨479, true, (104741/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [4, 30, 36, 41, 52, 10, 51], ⟨16, true, (47489/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [5, 31, 37, 42, 47, 13, 44], ⟨269, true, (26299/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [6, 32, 38, 43, 44, 7], ⟨136, true, (128433/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [7, 33, 39, 44, 41, 10], ⟨369, true, (123479/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [25, 7, 0, 45, 26, 12], ⟨146, false, (639603/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [26, 8, 1, 46, 26], ⟨469, false, (622851/1000000)⟩⟩]
def state2 : List Endpoint := [⟨469, false, (622851/1000000)⟩, ⟨146, false, (639603/1000000)⟩, ⟨369, true, (123479/1000000)⟩, ⟨136, true, (128433/1000000)⟩, ⟨269, true, (26299/200000)⟩, ⟨16, true, (47489/500000)⟩, ⟨479, true, (104741/1000000)⟩, ⟨145, false, (153/500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 12, 36, 38, 39, 34, 32], ⟨579, true, (30011/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 31, 7, 37, 17, 6, 57], ⟨17, true, (23821/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [2, 32, 8, 38, 50, 5, 17], ⟨137, true, (95781/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [3, 33, 9, 39, 47, 5], ⟨379, true, (31097/250000)⟩⟩, ⟨.polynomial 16, [32, 1, 42], ⟨347, false, (591933/1000000)⟩⟩, ⟨.polynomial 17, [41, 11, 35], ⟨469, true, (290741/1000000)⟩⟩, ⟨.polynomial 18, [39, 5, 36], ⟨569, true, (76511/250000)⟩⟩, ⟨.polynomial 3, [15, 52, 60, 55, 32], ⟨234, true, (21567/200000)⟩⟩]
def state3 : List Endpoint := [⟨234, true, (21567/200000)⟩, ⟨569, true, (76511/250000)⟩, ⟨469, true, (290741/1000000)⟩, ⟨347, false, (591933/1000000)⟩, ⟨379, true, (31097/250000)⟩, ⟨137, true, (95781/500000)⟩, ⟨17, true, (23821/250000)⟩, ⟨579, true, (30011/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 19, [0, 23, 16, 52, 36], ⟨239, true, (47973/500000)⟩⟩, ⟨.polynomial 20, [57, 51, 56, 6, 4], ⟨136, true, (34783/250000)⟩⟩, ⟨.polynomial 4, [57, 6, 54, 52, 5], ⟨369, true, (64289/500000)⟩⟩, ⟨.polynomial 5, [3, 25, 62, 55, 39], ⟨249, true, (43509/125000)⟩⟩, ⟨.polynomial 7, [70, 26, 68, 60, 36], ⟨14, true, (106709/1000000)⟩⟩, ⟨.polynomial 7, [71, 27, 69, 61, 42], ⟨139, true, (97783/1000000)⟩⟩, ⟨.polynomial 8, [58, 48, 0, 53, 40], ⟨149, true, (97791/1000000)⟩⟩, ⟨.polynomial 21, [65, 0, 45, 66, 19, 53, 16], ⟨279, true, (1901/20000)⟩⟩]
def state4 : List Endpoint := [⟨279, true, (1901/20000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨139, true, (97783/1000000)⟩, ⟨14, true, (106709/1000000)⟩, ⟨249, true, (43509/125000)⟩, ⟨369, true, (64289/500000)⟩, ⟨136, true, (34783/250000)⟩, ⟨239, true, (47973/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨279, true, (1901/20000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨139, true, (97783/1000000)⟩, ⟨14, true, (106709/1000000)⟩, ⟨249, true, (43509/125000)⟩, ⟨369, true, (64289/500000)⟩, ⟨136, true, (34783/250000)⟩, ⟨239, true, (47973/500000)⟩, ⟨234, true, (21567/200000)⟩, ⟨569, true, (76511/250000)⟩, ⟨469, true, (290741/1000000)⟩, ⟨347, false, (591933/1000000)⟩, ⟨137, true, (95781/500000)⟩, ⟨17, true, (23821/250000)⟩, ⟨146, false, (639603/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 23, 40, 41, 42, 43, 44, 45, 46, 49, 50, 52, 54, 55, 58, 60, 61, 62, 63, 64, 66, 67, 69, 70, 72, 74] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 9, [28, 1, 22, 33, 5, 26, 14], ⟨379, true, (2091/15625)⟩⟩, ⟨.polynomial 10, [34, 23, 2, 29, 3, 26, 20], ⟨167, true, (98567/1000000)⟩⟩, ⟨.polynomial 14, [10], ⟨123, true, (21567/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [23, 29, 15, 34, 32, 4], ⟨479, true, (26191/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [15, 29, 32, 36, 43, 7, 17], ⟨16, true, (11939/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [16, 30, 33, 37, 12, 9, 5], ⟨269, true, (134943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [17, 31, 34, 38, 35, 5], ⟨369, true, (130061/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [26, 17, 0, 39, 27, 8], ⟨146, false, (632721/1000000)⟩⟩]
def state5 : List Endpoint := [⟨146, false, (632721/1000000)⟩, ⟨369, true, (130061/1000000)⟩, ⟨269, true, (134943/1000000)⟩, ⟨16, true, (11939/125000)⟩, ⟨479, true, (26191/250000)⟩, ⟨123, true, (21567/200000)⟩, ⟨167, true, (98567/1000000)⟩, ⟨379, true, (2091/15625)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [27, 18, 1, 40, 27], ⟨469, false, (616269/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 7, 34, 35, 36, 33, 18], ⟨579, true, (62157/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 32, 6, 35, 13, 5, 48], ⟨17, true, (19099/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [2, 33, 7, 36, 44, 17, 13], ⟨137, true, (97393/500000)⟩⟩, ⟨.polynomial 16, [32, 0, 38], ⟨347, false, (588709/1000000)⟩⟩, ⟨.polynomial 17, [38, 9, 35], ⟨469, true, (72691/250000)⟩⟩, ⟨.polynomial 18, [37, 4, 36], ⟨569, true, (155157/500000)⟩⟩, ⟨.polynomial 3, [12, 45, 51, 48, 32], ⟨234, true, (108073/1000000)⟩⟩]
def state6 : List Endpoint := [⟨234, true, (108073/1000000)⟩, ⟨569, true, (155157/500000)⟩, ⟨469, true, (72691/250000)⟩, ⟨347, false, (588709/1000000)⟩, ⟨137, true, (97393/500000)⟩, ⟨17, true, (19099/200000)⟩, ⟨579, true, (62157/500000)⟩, ⟨469, false, (616269/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 19, [0, 18, 13, 45, 36], ⟨239, true, (97439/1000000)⟩⟩, ⟨.polynomial 20, [50, 45, 49, 5, 4], ⟨136, true, (140403/1000000)⟩⟩, ⟨.polynomial 4, [50, 17, 47, 46, 5], ⟨369, true, (130773/1000000)⟩⟩, ⟨.polynomial 5, [3, 20, 54, 48, 39], ⟨249, true, (87027/250000)⟩⟩, ⟨.polynomial 7, [59, 21, 58, 53, 36], ⟨14, true, (106719/1000000)⟩⟩, ⟨.polynomial 7, [60, 22, 59, 54, 42], ⟨139, true, (1528/15625)⟩⟩, ⟨.polynomial 8, [51, 46, 0, 49, 40], ⟨149, true, (1528/15625)⟩⟩, ⟨.polynomial 21, [57, 0, 45, 58, 17, 49, 15], ⟨279, true, (96591/1000000)⟩⟩]
def state7 : List Endpoint := [⟨279, true, (96591/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨139, true, (1528/15625)⟩, ⟨14, true, (106719/1000000)⟩, ⟨249, true, (87027/250000)⟩, ⟨369, true, (130773/1000000)⟩, ⟨136, true, (140403/1000000)⟩, ⟨239, true, (97439/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 9, [52, 1, 46, 57, 5, 50, 16], ⟨379, true, (67801/500000)⟩⟩, ⟨.polynomial 10, [58, 47, 2, 53, 3, 50, 44], ⟨167, true, (12321/125000)⟩⟩, ⟨.polynomial 14, [10], ⟨123, true, (108073/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [47, 53, 15, 58, 56, 4], ⟨479, true, (20953/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [15, 53, 56, 60, 67, 7, 17], ⟨16, true, (95561/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [16, 54, 57, 61, 12, 9, 5], ⟨269, true, (136457/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [17, 55, 58, 62, 59, 5], ⟨369, true, (65527/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [50, 17, 0, 63, 51, 8], ⟨146, false, (157921/250000)⟩⟩]
def state8 : List Endpoint := [⟨146, false, (157921/250000)⟩, ⟨369, true, (65527/500000)⟩, ⟨269, true, (136457/1000000)⟩, ⟨16, true, (95561/1000000)⟩, ⟨479, true, (20953/200000)⟩, ⟨123, true, (108073/1000000)⟩, ⟨167, true, (12321/125000)⟩, ⟨379, true, (67801/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨146, false, (157921/250000)⟩, ⟨369, true, (65527/500000)⟩, ⟨269, true, (136457/1000000)⟩, ⟨16, true, (95561/1000000)⟩, ⟨479, true, (20953/200000)⟩, ⟨123, true, (108073/1000000)⟩, ⟨167, true, (12321/125000)⟩, ⟨379, true, (67801/500000)⟩, ⟨149, true, (1528/15625)⟩, ⟨139, true, (1528/15625)⟩, ⟨14, true, (106719/1000000)⟩, ⟨136, true, (140403/1000000)⟩, ⟨569, true, (155157/500000)⟩, ⟨469, true, (72691/250000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 17, 18, 47, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [16, 13, 1, 28, 16], ⟨469, false, (153819/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 7, 22, 23, 24, 21, 13], ⟨579, true, (62497/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 20, 6, 23, 12, 5, 36], ⟨17, true, (95509/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [2, 21, 7, 24, 32, 14, 12], ⟨137, true, (39033/200000)⟩⟩, ⟨.polynomial 16, [21, 0, 26], ⟨347, false, (58833/100000)⟩⟩, ⟨.polynomial 17, [26, 9, 23], ⟨469, true, (58153/200000)⟩⟩, ⟨.polynomial 18, [25, 4, 24], ⟨569, true, (155497/500000)⟩⟩, ⟨.polynomial 3, [12, 33, 39, 36, 22], ⟨234, true, (21621/200000)⟩⟩]
def state9 : List Endpoint := [⟨234, true, (21621/200000)⟩, ⟨569, true, (155497/500000)⟩, ⟨469, true, (58153/200000)⟩, ⟨347, false, (58833/100000)⟩, ⟨137, true, (39033/200000)⟩, ⟨17, true, (95509/1000000)⟩, ⟨579, true, (62497/500000)⟩, ⟨469, false, (153819/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 19, [0, 17, 13, 33, 25], ⟨239, true, (3051/31250)⟩⟩, ⟨.polynomial 20, [38, 33, 37, 5, 4], ⟨136, true, (70277/500000)⟩⟩, ⟨.polynomial 4, [38, 17, 35, 34, 5], ⟨369, true, (65569/500000)⟩⟩, ⟨.polynomial 5, [3, 19, 42, 36, 28], ⟨249, true, (348111/1000000)⟩⟩, ⟨.polynomial 21, [42, 20, 30, 43, 14, 34, 12], ⟨279, true, (24243/250000)⟩⟩, ⟨.polynomial 9, [37, 21, 31, 42, 2, 35, 13], ⟨379, true, (67939/500000)⟩⟩, ⟨.polynomial 14, [6], ⟨123, true, (21621/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [10, 36, 39, 43, 50, 25, 12], ⟨16, true, (19113/200000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (19113/200000)⟩, ⟨123, true, (21621/200000)⟩, ⟨379, true, (67939/500000)⟩, ⟨279, true, (24243/250000)⟩, ⟨249, true, (348111/1000000)⟩, ⟨369, true, (65569/500000)⟩, ⟨136, true, (70277/500000)⟩, ⟨239, true, (3051/31250)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [11, 37, 40, 44, 7, 4, 3], ⟨269, true, (5471/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [12, 38, 41, 45, 42, 3], ⟨369, true, (65591/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [34, 12, 0, 46, 35, 26], ⟨146, false, (12631/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [35, 13, 1, 47, 35], ⟨469, false, (153787/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 26, 41, 42, 43, 40, 13], ⟨579, true, (125101/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 39, 25, 42, 31, 5, 55], ⟨17, true, (9551/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [2, 40, 26, 43, 51, 12, 31], ⟨137, true, (195211/1000000)⟩⟩, ⟨.polynomial 16, [40, 0, 45], ⟨347, false, (147071/250000)⟩⟩]
def state11 : List Endpoint := [⟨347, false, (147071/250000)⟩, ⟨137, true, (195211/1000000)⟩, ⟨17, true, (9551/100000)⟩, ⟨579, true, (125101/1000000)⟩, ⟨469, false, (153787/250000)⟩, ⟨146, false, (12631/20000)⟩, ⟨369, true, (65591/500000)⟩, ⟨269, true, (5471/40000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 18, [43, 3, 42], ⟨569, true, (311101/1000000)⟩⟩, ⟨.polynomial 3, [10, 51, 57, 54, 40], ⟨234, true, (108109/1000000)⟩⟩, ⟨.polynomial 19, [0, 35, 11, 51, 43], ⟨239, true, (48829/500000)⟩⟩, ⟨.polynomial 20, [56, 51, 55, 4, 3], ⟨136, true, (35143/250000)⟩⟩, ⟨.polynomial 4, [56, 14, 53, 52, 4], ⟨369, true, (16399/125000)⟩⟩, ⟨.polynomial 5, [3, 37, 60, 54, 46], ⟨249, true, (21757/62500)⟩⟩, ⟨.polynomial 21, [60, 38, 48, 61, 13, 52, 11], ⟨279, true, (1213/12500)⟩⟩, ⟨.polynomial 9, [55, 39, 49, 60, 2, 53, 12], ⟨379, true, (27183/200000)⟩⟩]
def state12 : List Endpoint := [⟨379, true, (27183/200000)⟩, ⟨279, true, (1213/12500)⟩, ⟨249, true, (21757/62500)⟩, ⟨369, true, (16399/125000)⟩, ⟨136, true, (35143/250000)⟩, ⟨239, true, (48829/500000)⟩, ⟨234, true, (108109/1000000)⟩, ⟨569, true, (311101/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨379, true, (27183/200000)⟩, ⟨279, true, (1213/12500)⟩, ⟨249, true, (21757/62500)⟩, ⟨136, true, (35143/250000)⟩, ⟨239, true, (48829/500000)⟩, ⟨234, true, (108109/1000000)⟩, ⟨569, true, (311101/1000000)⟩, ⟨347, false, (147071/250000)⟩, ⟨17, true, (9551/100000)⟩, ⟨16, true, (19113/200000)⟩, ⟨469, true, (58153/200000)⟩, ⟨479, true, (20953/200000)⟩, ⟨167, true, (12321/125000)⟩, ⟨149, true, (1528/15625)⟩, ⟨139, true, (1528/15625)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 4, 5, 6, 7, 8, 10, 16, 26, 36, 38, 40, 41, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 14, [5], ⟨123, true, (108109/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [8, 23, 26, 30, 5, 3, 2], ⟨269, true, (34207/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [9, 24, 27, 31, 28, 2], ⟨369, true, (65599/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [20, 13, 0, 32, 21, 16], ⟨146, false, (315767/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [21, 14, 1, 33, 21], ⟨469, false, (153783/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [1, 17, 27, 28, 10, 4, 39], ⟨237, true, (97583/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 18, 28, 29, 30, 27, 12], ⟨579, true, (125117/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [2, 26, 18, 29, 37, 10, 21], ⟨137, true, (12201/62500)⟩⟩]
def state13 : List Endpoint := [⟨137, true, (12201/62500)⟩, ⟨579, true, (125117/1000000)⟩, ⟨237, true, (97583/1000000)⟩, ⟨469, false, (153783/250000)⟩, ⟨146, false, (315767/500000)⟩, ⟨369, true, (65599/500000)⟩, ⟨269, true, (34207/250000)⟩, ⟨123, true, (108109/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 16, [26, 0, 31], ⟨347, false, (588279/1000000)⟩⟩, ⟨.polynomial 18, [29, 2, 28], ⟨569, true, (311117/1000000)⟩⟩, ⟨.polynomial 3, [9, 37, 43, 40, 26], ⟨234, true, (10811/100000)⟩⟩, ⟨.polynomial 19, [0, 25, 10, 37, 29], ⟨239, true, (97661/1000000)⟩⟩, ⟨.polynomial 4, [41, 12, 38, 37, 3], ⟨369, true, (131199/1000000)⟩⟩, ⟨.polynomial 21, [44, 26, 32, 45, 11, 36, 9], ⟨279, true, (1941/20000)⟩⟩, ⟨.polynomial 9, [39, 27, 33, 44, 1, 37, 10], ⟨379, true, (1699/12500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [6, 37, 40, 44, 3, 17, 1], ⟨269, true, (34209/250000)⟩⟩]
def state14 : List Endpoint := [⟨269, true, (34209/250000)⟩, ⟨379, true, (1699/12500)⟩, ⟨279, true, (1941/20000)⟩, ⟨369, true, (131199/1000000)⟩, ⟨239, true, (97661/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨569, true, (311117/1000000)⟩, ⟨347, false, (588279/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [7, 38, 41, 45, 42, 1], ⟨369, true, (82/625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [34, 27, 0, 46, 35, 30], ⟨146, false, (157883/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 30, 40, 41, 42, 39, 8], ⟨579, true, (391/3125)⟩⟩, ⟨.polynomial 18, [39, 0, 38], ⟨569, true, (3889/12500)⟩⟩, ⟨.polynomial 21, [51, 33, 39, 52, 4, 43, 2], ⟨279, true, (97051/1000000)⟩⟩]
def state15 : List Endpoint := [⟨279, true, (97051/1000000)⟩, ⟨569, true, (3889/12500)⟩, ⟨579, true, (391/3125)⟩, ⟨146, false, (157883/250000)⟩, ⟨369, true, (82/625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-3889/12500),[])]
def factor5 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-19113/200000),[])]
def factor6 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-97583/1000000),[])]
def factor7 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-9551/100000),[])]
def factor8 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-82/625),[])]
def factor9 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-97051/1000000),[])]
def factor11 : Polynomial := [(1,[5]),(-1,[3])]
def factor12 : Polynomial := [(1,[4]),(-1,[3])]
def factor13 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor15 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-279/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-1699/12500),[])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state15, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (3889/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((3889/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (19113/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((19113/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (97583/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((97583/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (9551/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((9551/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (82/625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((82/625):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (97051/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((97051/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (1699/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((1699/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(138761/250000)), ((31/251),(31657/55000)), ((467779/1000000),(220/251)), ((97273/200000),(220/251)), ((97273/200000),(220/251)), ((97273/200000),(220/251)), ((22287/62500),(220/251)), ((31/251),(29341/50000)), ((35857/200000),(764497/1000000)), ((64797/500000),(156699/200000)), ((630603/1000000),1), ((31/251),(31657/55000)), ((31/251),(143101/500000)), ((324439/500000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((63457/500000),(220/251)), ((31/251),(29341/50000)), ((126841/1000000),(220/251)), ((64797/500000),(220/251)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(144657/500000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(611627/1000000)⟩, ⟨1,12,false,(144657/500000)⟩, ⟨2,3,true,(446507/1000000)⟩, ⟨3,13,true,(611627/1000000)⟩, ⟨4,7,false,(29341/50000)⟩, ⟨5,6,true,(63457/500000)⟩, ⟨6,9,true,(64797/500000)⟩, ⟨7,8,true,(126841/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(138761/250000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((467779/1000000),(220/251)), ((446507/1000000),(220/251)), ((446507/1000000),(220/251)), ((17511/50000),(220/251)), ((31/251),(29341/50000)), ((38787/250000),(220/251)), ((64797/500000),(156699/200000)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(144657/500000)), ((630603/1000000),1)]
def cutGroup1 : List Cut := [⟨8,6,true,(17511/50000)⟩, ⟨9,9,false,(156699/200000)⟩, ⟨10,8,true,(38787/250000)⟩, ⟨11,5,true,(446507/1000000)⟩, ⟨12,4,true,(446507/1000000)⟩, ⟨13,0,false,(138761/250000)⟩, ⟨14,3,true,(467779/1000000)⟩, ⟨3,13,true,(630603/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(138761/250000)), ((31/251),(31657/55000)), ((446507/1000000),(220/251)), ((467779/1000000),(220/251)), ((467779/1000000),(220/251)), ((467779/1000000),(220/251)), ((352453/1000000),(220/251)), ((31/251),(29341/50000)), ((839/5000),(19801/25000)), ((64797/500000),(156699/200000)), ((630603/1000000),1), ((31/251),(31657/55000)), ((31/251),(144657/500000)), ((630603/1000000),1)]
def cutGroup2 : List Cut := [⟨15,8,false,(19801/25000)⟩, ⟨8,6,true,(352453/1000000)⟩, ⟨16,8,true,(156481/1000000)⟩, ⟨10,8,true,(839/5000)⟩, ⟨11,5,true,(467779/1000000)⟩, ⟨17,2,true,(446507/1000000)⟩, ⟨12,4,true,(467779/1000000)⟩, ⟨0,10,true,(630603/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(138761/250000)), ((31/251),(31657/55000)), ((446507/1000000),(220/251)), ((97273/200000),(220/251)), ((467779/1000000),(220/251)), ((97273/200000),(220/251)), ((22287/62500),(220/251)), ((31/251),(29341/50000)), ((35857/200000),(764497/1000000)), ((64797/500000),(156699/200000)), ((630603/1000000),1), ((31/251),(31657/55000)), ((31/251),(143101/500000)), ((324439/500000),1)]
def cutGroup3 : List Cut := [⟨1,12,false,(143101/500000)⟩, ⟨14,3,true,(97273/200000)⟩, ⟨3,13,true,(324439/500000)⟩, ⟨15,8,false,(764497/1000000)⟩, ⟨8,6,true,(22287/62500)⟩, ⟨16,8,true,(176759/1000000)⟩, ⟨10,8,true,(35857/200000)⟩, ⟨11,5,true,(97273/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨17,2,true,(467779/1000000)⟩, ⟨12,4,true,(97273/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state15, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  exact coordinate_bounds p hs hstate15


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,2,1) false, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (4,6,9) false, Bracket.fact (0,6,9) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-761440593/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,6,9) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((17062197/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (4,6,9) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  let tb10 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,2,9) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: tb2
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht2 (by rfl)
  exact ht10

def seeds : List Endpoint := [⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52541211601/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (457753819877/1100000000000)⟩, ⟨124, true, (97273/200000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52541211601/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52541211601/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (457753819877/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-457753819877/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (97273/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-97273/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(-1,[346, 379]), (1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(1,[134, 479]), (-1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [[(-1,[367, 149]), (-1,[679, 134]), (1,[379, 146]), (-1,[369, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 6 9 3 4 1 7
def clause : Clause := [[(-1,[134, 679]), (-1,[147, 369]), (1,[137, 469]), (-1,[347, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C13

namespace C14
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C14

namespace C15
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    signed_clause hs C13.terms (by simpa [C13.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C14.terms (by
      have h := p.upper_area.1
      norm_num [C14.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 22, 18], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [3, 23, 17], ⟨469, false, (25919/40000)⟩⟩, ⟨.polynomial 2, [4, 17, 12], ⟨347, false, (25919/40000)⟩⟩, ⟨.polynomial 3, [34, 23, 32, 26, 3], ⟨234, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [26, 19, 23, 21, 1], ⟨369, true, (112953/1000000)⟩⟩, ⟨.polynomial 5, [26, 17, 24, 18, 8], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [39, 18, 38, 29, 10], ⟨139, true, (243/2500)⟩⟩, ⟨.polynomial 7, [26, 16, 0, 21, 8], ⟨149, true, (97719/1000000)⟩⟩]
def state0 : List Endpoint := [⟨149, true, (97719/1000000)⟩, ⟨139, true, (243/2500)⟩, ⟨479, true, (103239/1000000)⟩, ⟨369, true, (112953/1000000)⟩, ⟨234, true, (106073/1000000)⟩, ⟨347, false, (25919/40000)⟩, ⟨469, false, (25919/40000)⟩, ⟨146, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [25, 0, 13, 31, 3, 21, 7], ⟨379, true, (60923/500000)⟩⟩, ⟨.polynomial 9, [32, 14, 1, 26, 2, 20, 11], ⟨167, true, (99127/1000000)⟩⟩, ⟨.polynomial 10, [33, 15, 23, 5, 31, 16, 8], ⟨137, true, (7793/50000)⟩⟩, ⟨.polynomial 11, [13, 2, 5], ⟨347, false, (60889/100000)⟩⟩, ⟨.polynomial 12, [23, 6, 17], ⟨469, true, (289239/1000000)⟩⟩, ⟨.polynomial 13, [9], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 14, [37], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [18, 28, 4, 36, 34, 7], ⟨479, true, (104741/1000000)⟩⟩]
def state1 : List Endpoint := [⟨479, true, (104741/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (106073/1000000)⟩, ⟨469, true, (289239/1000000)⟩, ⟨347, false, (60889/100000)⟩, ⟨137, true, (7793/50000)⟩, ⟨167, true, (99127/1000000)⟩, ⟨379, true, (60923/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [4, 27, 33, 38, 44, 42, 40], ⟨269, true, (28471/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [5, 28, 34, 39, 40, 6], ⟨136, true, (25961/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [6, 29, 35, 40, 37, 9], ⟨369, true, (124609/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [21, 6, 0, 41, 22, 11], ⟨146, false, (318447/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [22, 7, 1, 42, 22], ⟨469, false, (308183/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 11, 32, 34, 35, 30, 28], ⟨579, true, (120159/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [1, 27, 6, 33, 45, 4, 15], ⟨137, true, (48197/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [2, 28, 7, 34, 42, 4], ⟨379, true, (1967/15625)⟩⟩]
def state2 : List Endpoint := [⟨379, true, (1967/15625)⟩, ⟨137, true, (48197/250000)⟩, ⟨579, true, (120159/1000000)⟩, ⟨469, false, (308183/500000)⟩, ⟨146, false, (318447/500000)⟩, ⟨369, true, (124609/1000000)⟩, ⟨136, true, (25961/200000)⟩, ⟨269, true, (28471/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 15, [27, 1, 37], ⟨347, false, (590707/1000000)⟩⟩, ⟨.polynomial 16, [36, 9, 30], ⟨469, true, (290741/1000000)⟩⟩, ⟨.polynomial 17, [34, 4, 31], ⟨569, true, (306159/1000000)⟩⟩, ⟨.polynomial 3, [13, 47, 56, 50, 27], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 18, [0, 21, 14, 47, 31], ⟨239, true, (47973/500000)⟩⟩, ⟨.polynomial 19, [52, 46, 51, 6, 4], ⟨136, true, (69807/500000)⟩⟩, ⟨.polynomial 4, [52, 6, 49, 47, 5], ⟨369, true, (129081/1000000)⟩⟩, ⟨.polynomial 6, [64, 23, 63, 54, 35], ⟨139, true, (97783/1000000)⟩⟩]
def state3 : List Endpoint := [⟨139, true, (97783/1000000)⟩, ⟨369, true, (129081/1000000)⟩, ⟨136, true, (69807/500000)⟩, ⟨239, true, (47973/500000)⟩, ⟨234, true, (21567/200000)⟩, ⟨569, true, (306159/1000000)⟩, ⟨469, true, (290741/1000000)⟩, ⟨347, false, (590707/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 7, [51, 41, 0, 46, 33], ⟨149, true, (97791/1000000)⟩⟩, ⟨.polynomial 20, [58, 0, 38, 60, 16, 46, 13], ⟨279, true, (21217/200000)⟩⟩, ⟨.polynomial 8, [51, 1, 39, 57, 3, 47, 14], ⟨379, true, (67233/500000)⟩⟩, ⟨.polynomial 9, [58, 40, 2, 52, 3, 46, 37], ⟨167, true, (62/625)⟩⟩, ⟨.polynomial 13, [8], ⟨123, true, (21567/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [40, 50, 14, 58, 56, 4], ⟨479, true, (26191/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [13, 49, 55, 60, 9, 64, 4], ⟨269, true, (147953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [14, 50, 56, 61, 58, 4], ⟨369, true, (2038/15625)⟩⟩]
def state4 : List Endpoint := [⟨369, true, (2038/15625)⟩, ⟨269, true, (147953/1000000)⟩, ⟨479, true, (26191/250000)⟩, ⟨123, true, (21567/200000)⟩, ⟨167, true, (62/625)⟩, ⟨379, true, (67233/500000)⟩, ⟨279, true, (21217/200000)⟩, ⟨149, true, (97791/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨369, true, (2038/15625)⟩, ⟨269, true, (147953/1000000)⟩, ⟨479, true, (26191/250000)⟩, ⟨123, true, (21567/200000)⟩, ⟨167, true, (62/625)⟩, ⟨379, true, (67233/500000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨139, true, (97783/1000000)⟩, ⟨136, true, (69807/500000)⟩, ⟨569, true, (306159/1000000)⟩, ⟨469, true, (290741/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52541211601/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (457753819877/1100000000000)⟩, ⟨124, true, (97273/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 10, 13, 14, 25, 40, 41, 42, 43, 44, 45, 48, 49, 51, 53, 54, 57, 59, 60, 61, 62, 63, 65, 66, 67, 69, 70, 72, 73] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [14, 10, 0, 27, 15, 6], ⟨146, false, (315383/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [15, 11, 1, 28, 15], ⟨469, false, (610543/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 6, 22, 23, 24, 21, 11], ⟨579, true, (31107/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [1, 20, 5, 23, 31, 11, 10], ⟨137, true, (97889/500000)⟩⟩, ⟨.polynomial 15, [19, 0, 25], ⟨347, false, (587717/1000000)⟩⟩, ⟨.polynomial 16, [25, 7, 22], ⟨469, true, (72691/250000)⟩⟩, ⟨.polynomial 17, [24, 3, 23], ⟨569, true, (77607/250000)⟩⟩, ⟨.polynomial 3, [10, 32, 39, 35, 19], ⟨234, true, (108073/1000000)⟩⟩]
def state5 : List Endpoint := [⟨234, true, (108073/1000000)⟩, ⟨569, true, (77607/250000)⟩, ⟨469, true, (72691/250000)⟩, ⟨347, false, (587717/1000000)⟩, ⟨137, true, (97889/500000)⟩, ⟨579, true, (31107/250000)⟩, ⟨469, false, (610543/1000000)⟩, ⟨146, false, (315383/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 18, [0, 15, 11, 32, 23], ⟨239, true, (97439/1000000)⟩⟩, ⟨.polynomial 19, [37, 32, 36, 5, 4], ⟨136, true, (140797/1000000)⟩⟩, ⟨.polynomial 4, [37, 15, 34, 33, 5], ⟨369, true, (26219/200000)⟩⟩, ⟨.polynomial 6, [46, 17, 45, 39, 27], ⟨139, true, (1528/15625)⟩⟩, ⟨.polynomial 7, [36, 31, 0, 34, 25], ⟨149, true, (1528/15625)⟩⟩, ⟨.polynomial 20, [42, 0, 30, 44, 14, 34, 12], ⟨279, true, (53971/500000)⟩⟩, ⟨.polynomial 8, [37, 1, 31, 42, 3, 35, 13], ⟨379, true, (13607/100000)⟩⟩, ⟨.polynomial 9, [43, 32, 2, 38, 3, 35, 29], ⟨167, true, (99201/1000000)⟩⟩]
def state6 : List Endpoint := [⟨167, true, (99201/1000000)⟩, ⟨379, true, (13607/100000)⟩, ⟨279, true, (53971/500000)⟩, ⟨149, true, (1528/15625)⟩, ⟨139, true, (1528/15625)⟩, ⟨369, true, (26219/200000)⟩, ⟨136, true, (140797/1000000)⟩, ⟨239, true, (97439/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 13, [8], ⟨123, true, (108073/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [32, 38, 13, 43, 41, 4], ⟨479, true, (20953/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [13, 38, 41, 45, 9, 48, 4], ⟨269, true, (37383/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [14, 39, 42, 46, 43, 4], ⟨369, true, (131349/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [34, 14, 0, 47, 35, 7], ⟨146, false, (314901/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [35, 15, 1, 48, 35], ⟨469, false, (304813/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 6, 42, 43, 44, 41, 15], ⟨579, true, (62553/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [1, 40, 5, 43, 51, 13, 11], ⟨137, true, (39227/200000)⟩⟩]
def state7 : List Endpoint := [⟨137, true, (39227/200000)⟩, ⟨579, true, (62553/500000)⟩, ⟨469, false, (304813/500000)⟩, ⟨146, false, (314901/500000)⟩, ⟨369, true, (131349/1000000)⟩, ⟨269, true, (37383/250000)⟩, ⟨479, true, (20953/200000)⟩, ⟨123, true, (108073/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 15, [39, 0, 45], ⟨347, false, (3671/6250)⟩⟩, ⟨.polynomial 16, [45, 7, 42], ⟨469, true, (58153/200000)⟩⟩, ⟨.polynomial 17, [44, 3, 43], ⟨569, true, (155553/500000)⟩⟩, ⟨.polynomial 3, [10, 52, 59, 55, 39], ⟨234, true, (21621/200000)⟩⟩, ⟨.polynomial 18, [0, 16, 11, 52, 43], ⟨239, true, (3051/31250)⟩⟩, ⟨.polynomial 19, [57, 52, 56, 5, 4], ⟨136, true, (7047/50000)⟩⟩, ⟨.polynomial 4, [57, 15, 54, 53, 5], ⟨369, true, (131429/1000000)⟩⟩, ⟨.polynomial 20, [60, 18, 48, 62, 12, 52, 10], ⟨279, true, (5417/50000)⟩⟩]
def state8 : List Endpoint := [⟨279, true, (5417/50000)⟩, ⟨369, true, (131429/1000000)⟩, ⟨136, true, (7047/50000)⟩, ⟨239, true, (3051/31250)⟩, ⟨234, true, (21621/200000)⟩, ⟨569, true, (155553/500000)⟩, ⟨469, true, (58153/200000)⟩, ⟨347, false, (3671/6250)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨279, true, (5417/50000)⟩, ⟨369, true, (131429/1000000)⟩, ⟨136, true, (7047/50000)⟩, ⟨239, true, (3051/31250)⟩, ⟨234, true, (21621/200000)⟩, ⟨569, true, (155553/500000)⟩, ⟨469, true, (58153/200000)⟩, ⟨347, false, (3671/6250)⟩, ⟨146, false, (314901/500000)⟩, ⟨479, true, (20953/200000)⟩, ⟨167, true, (99201/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨139, true, (1528/15625)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52541211601/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (457753819877/1100000000000)⟩, ⟨124, true, (97273/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 11, 14, 16, 19, 20, 43, 44, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 8, [23, 11, 17, 28, 1, 21, 8], ⟨379, true, (136327/1000000)⟩⟩, ⟨.polynomial 13, [5], ⟨123, true, (21621/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [9, 22, 25, 29, 5, 32, 2], ⟨269, true, (74879/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [10, 23, 26, 30, 27, 2], ⟨369, true, (13147/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [19, 10, 0, 31, 20, 15], ⟨146, false, (25187/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [20, 11, 1, 32, 20], ⟨469, false, (121901/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 16, 26, 27, 28, 25, 11], ⟨579, true, (125213/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [1, 24, 16, 27, 35, 9, 19], ⟨137, true, (196179/1000000)⟩⟩]
def state9 : List Endpoint := [⟨137, true, (196179/1000000)⟩, ⟨579, true, (125213/1000000)⟩, ⟨469, false, (121901/200000)⟩, ⟨146, false, (25187/40000)⟩, ⟨369, true, (13147/100000)⟩, ⟨269, true, (74879/500000)⟩, ⟨123, true, (21621/200000)⟩, ⟨379, true, (136327/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 15, [24, 0, 29], ⟨347, false, (146829/250000)⟩⟩, ⟨.polynomial 17, [27, 2, 26], ⟨569, true, (311213/1000000)⟩⟩, ⟨.polynomial 3, [8, 35, 42, 38, 24], ⟨234, true, (108109/1000000)⟩⟩, ⟨.polynomial 18, [0, 23, 9, 35, 27], ⟨239, true, (48829/500000)⟩⟩, ⟨.polynomial 19, [40, 35, 39, 4, 3], ⟨136, true, (140957/1000000)⟩⟩, ⟨.polynomial 4, [40, 12, 37, 36, 4], ⟨369, true, (3287/25000)⟩⟩, ⟨.polynomial 20, [43, 25, 31, 45, 11, 35, 9], ⟨279, true, (21679/200000)⟩⟩, ⟨.polynomial 8, [38, 26, 32, 43, 1, 36, 10], ⟨379, true, (68181/500000)⟩⟩]
def state10 : List Endpoint := [⟨379, true, (68181/500000)⟩, ⟨279, true, (21679/200000)⟩, ⟨369, true, (3287/25000)⟩, ⟨136, true, (140957/1000000)⟩, ⟨239, true, (48829/500000)⟩, ⟨234, true, (108109/1000000)⟩, ⟨569, true, (311213/1000000)⟩, ⟨347, false, (146829/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 13, [5], ⟨123, true, (108109/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [8, 37, 40, 44, 5, 47, 2], ⟨269, true, (37447/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [9, 38, 41, 45, 42, 2], ⟨369, true, (26297/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [34, 25, 0, 46, 35, 30], ⟨146, false, (629659/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [35, 26, 1, 47, 35], ⟨469, false, (60949/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 31, 41, 42, 43, 40, 11], ⟨579, true, (125229/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [1, 39, 31, 42, 50, 9, 34], ⟨137, true, (24523/125000)⟩⟩, ⟨.polynomial 15, [39, 0, 44], ⟨347, false, (587311/1000000)⟩⟩]
def state11 : List Endpoint := [⟨347, false, (587311/1000000)⟩, ⟨137, true, (24523/125000)⟩, ⟨579, true, (125229/1000000)⟩, ⟨469, false, (60949/100000)⟩, ⟨146, false, (629659/1000000)⟩, ⟨369, true, (26297/200000)⟩, ⟨269, true, (37447/250000)⟩, ⟨123, true, (108109/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 17, [42, 2, 41], ⟨569, true, (311229/1000000)⟩⟩, ⟨.polynomial 3, [8, 50, 57, 53, 39], ⟨234, true, (10811/100000)⟩⟩, ⟨.polynomial 18, [0, 38, 9, 50, 42], ⟨239, true, (97661/1000000)⟩⟩, ⟨.polynomial 19, [55, 50, 54, 4, 3], ⟨136, true, (140959/1000000)⟩⟩, ⟨.polynomial 4, [55, 12, 52, 51, 4], ⟨369, true, (65743/500000)⟩⟩, ⟨.polynomial 20, [58, 40, 46, 60, 11, 50, 9], ⟨279, true, (54201/500000)⟩⟩, ⟨.polynomial 8, [53, 41, 47, 58, 1, 51, 10], ⟨379, true, (136367/1000000)⟩⟩, ⟨.polynomial 13, [5], ⟨123, true, (10811/100000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (10811/100000)⟩, ⟨379, true, (136367/1000000)⟩, ⟨279, true, (54201/500000)⟩, ⟨369, true, (65743/500000)⟩, ⟨136, true, (140959/1000000)⟩, ⟨239, true, (97661/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨569, true, (311229/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨123, true, (10811/100000)⟩, ⟨379, true, (136367/1000000)⟩, ⟨279, true, (54201/500000)⟩, ⟨136, true, (140959/1000000)⟩, ⟨239, true, (97661/1000000)⟩, ⟨234, true, (10811/100000)⟩, ⟨569, true, (311229/1000000)⟩, ⟨347, false, (587311/1000000)⟩, ⟨469, true, (58153/200000)⟩, ⟨479, true, (20953/200000)⟩, ⟨167, true, (99201/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨139, true, (1528/15625)⟩, ⟨145, false, (153/500)⟩, ⟨349, false, (52541211601/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (457753819877/1100000000000)⟩, ⟨124, true, (97273/200000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 4, 5, 6, 7, 8, 38, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [7, 19, 22, 26, 4, 29, 2], ⟨269, true, (4681/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [8, 20, 23, 27, 24, 2], ⟨369, true, (131487/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [16, 10, 0, 28, 17, 13], ⟨146, false, (629657/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [17, 11, 1, 29, 17], ⟨469, false, (38093/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [1, 14, 23, 24, 9, 4, 35], ⟨237, true, (24403/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 15, 24, 25, 26, 23, 11], ⟨579, true, (7827/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [2, 22, 15, 25, 33, 9, 18], ⟨137, true, (39237/200000)⟩⟩, ⟨.polynomial 15, [22, 0, 27], ⟨347, false, (58731/100000)⟩⟩]
def state13 : List Endpoint := [⟨347, false, (58731/100000)⟩, ⟨137, true, (39237/200000)⟩, ⟨579, true, (7827/62500)⟩, ⟨237, true, (24403/250000)⟩, ⟨469, false, (38093/62500)⟩, ⟨146, false, (629657/1000000)⟩, ⟨369, true, (131487/1000000)⟩, ⟨269, true, (4681/31250)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 17, [25, 2, 24], ⟨569, true, (4863/15625)⟩⟩, ⟨.polynomial 18, [14, 21, 9, 32, 24], ⟨239, true, (48831/500000)⟩⟩, ⟨.polynomial 20, [38, 21, 26, 40, 9, 30, 7], ⟨279, true, (108403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [3, 30, 33, 37, 1, 40, 0], ⟨269, true, (149793/1000000)⟩⟩, ⟨.polynomial 20, [40, 23, 28, 42, 0, 32, 9], ⟨279, true, (27101/250000)⟩⟩]
def state14 : List Endpoint := [⟨279, true, (27101/250000)⟩, ⟨269, true, (149793/1000000)⟩, ⟨279, true, (108403/1000000)⟩, ⟨239, true, (48831/500000)⟩, ⟨569, true, (4863/15625)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-4863/15625),[])]
def factor6 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-24403/250000),[])]
def factor7 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-279/1000),[])]
def factor8 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-131487/1000000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-136367/1000000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-27101/250000),[])]
def factor11 : Polynomial := [(1,[5]),(-1,[3])]
def factor12 : Polynomial := [(1,[2]),(-1,[4])]
def factor13 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state14, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (4863/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((4863/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (24403/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((24403/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (131487/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((131487/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (136367/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((136367/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (27101/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((27101/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(136261/250000)), ((31/251),(31657/55000)), ((32027/62500),(220/251)), ((13009/25000),(220/251)), ((13009/25000),(220/251)), ((13009/25000),(220/251)), ((370113/1000000),(220/251)), ((31/251),(586671/1000000)), ((8717/40000),(716029/1000000)), ((4051/31250),(156699/200000)), ((169413/250000),1), ((31/251),(31657/55000)), ((31/251),(55697/200000)), ((687239/1000000),1)]

def box0 : Box := [((31/251),(551549/1000000)), ((31/251),(31657/55000)), ((467779/1000000),(220/251)), ((501273/1000000),(220/251)), ((97273/200000),(220/251)), ((97273/200000),(220/251)), ((22287/62500),(220/251)), ((31/251),(586671/1000000)), ((35857/200000),(92883/125000)), ((4051/31250),(156699/200000)), ((324439/500000),1), ((31/251),(31657/55000)), ((31/251),(70801/250000)), ((132969/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(551549/1000000)⟩, ⟨1,10,true,(324439/500000)⟩, ⟨2,12,false,(70801/250000)⟩, ⟨3,3,true,(501273/1000000)⟩, ⟨4,13,true,(132969/200000)⟩, ⟨5,7,false,(586671/1000000)⟩, ⟨6,9,true,(4051/31250)⟩, ⟨7,8,false,(92883/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(548109/1000000)), ((31/251),(31657/55000)), ((97273/200000),(220/251)), ((501273/1000000),(220/251)), ((501273/1000000),(220/251)), ((501273/1000000),(220/251)), ((361757/1000000),(220/251)), ((31/251),(586671/1000000)), ((102939/500000),(92883/125000)), ((4051/31250),(156699/200000)), ((132969/200000),1), ((31/251),(31657/55000)), ((31/251),(70801/250000)), ((132969/200000),1)]
def cutGroup1 : List Cut := [⟨8,6,true,(361757/1000000)⟩, ⟨9,8,true,(48559/250000)⟩, ⟨10,8,true,(102939/500000)⟩, ⟨11,5,true,(501273/1000000)⟩, ⟨12,2,true,(97273/200000)⟩, ⟨13,4,true,(501273/1000000)⟩, ⟨0,0,false,(548109/1000000)⟩, ⟨1,10,true,(132969/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(548109/1000000)), ((31/251),(31657/55000)), ((97273/200000),(220/251)), ((32027/62500),(220/251)), ((501273/1000000),(220/251)), ((32027/62500),(220/251)), ((22891/62500),(220/251)), ((31/251),(586671/1000000)), ((42573/200000),(727237/1000000)), ((4051/31250),(156699/200000)), ((132969/200000),1), ((31/251),(31657/55000)), ((31/251),(56117/200000)), ((169413/250000),1)]
def cutGroup2 : List Cut := [⟨2,12,false,(56117/200000)⟩, ⟨3,3,true,(32027/62500)⟩, ⟨4,13,true,(169413/250000)⟩, ⟨7,8,false,(727237/1000000)⟩, ⟨8,6,true,(22891/62500)⟩, ⟨9,8,true,(20713/100000)⟩, ⟨10,8,true,(42573/200000)⟩, ⟨11,5,true,(32027/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(136261/250000)), ((31/251),(31657/55000)), ((501273/1000000),(220/251)), ((13009/25000),(220/251)), ((32027/62500),(220/251)), ((32027/62500),(220/251)), ((22891/62500),(220/251)), ((31/251),(586671/1000000)), ((42573/200000),(727237/1000000)), ((4051/31250),(156699/200000)), ((169413/250000),1), ((31/251),(31657/55000)), ((31/251),(55697/200000)), ((687239/1000000),1)]
def cutGroup3 : List Cut := [⟨12,2,true,(501273/1000000)⟩, ⟨13,4,true,(32027/62500)⟩, ⟨0,0,false,(136261/250000)⟩, ⟨1,10,true,(169413/250000)⟩, ⟨2,3,true,(516913/1000000)⟩, ⟨2,12,false,(55697/200000)⟩, ⟨3,3,true,(13009/25000)⟩, ⟨4,13,true,(687239/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨7,8,false,(716029/1000000)⟩, ⟨8,6,true,(370113/1000000)⟩, ⟨9,8,true,(54117/250000)⟩, ⟨10,8,true,(8717/40000)⟩, ⟨11,5,true,(13009/25000)⟩, ⟨12,2,true,(32027/62500)⟩, ⟨13,4,true,(13009/25000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state14, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP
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
  exact coordinate_bounds p hbox hs hstate14


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHP hEHQ hAFP hAFQ hAEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.BoundsRppmmm
