module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmpmppmmmpm

/-! Scalar-area row `rmmpmppmmmpm` of the six-contact IIRR proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperPairSidePair

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (vertices physical triangleTests_sound)
open UpperSidePairTop (coords unsigned_le_of_corners)
open OneCorner.LowerCentralSidePair (Domain)
open OneCorner.Pentagon (triangleCost quadCost)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X

open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars Relation SignedPoly)
open ScalarTrace


namespace rmmpmppmmmpm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩,
    ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩,
    ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩, ⟨areaIndex (2,3,1),false,(5123/10000)⟩, ⟨areaIndex (0,1,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,1,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,8),true,(279/1000)⟩,
    ⟨areaIndex (4,1,7),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(279/1000)⟩,
    ⟨areaIndex (3,6,8),true,(279/1000)⟩, ⟨areaIndex (3,1,8),true,(347/500)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,1),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,6),true,(93/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(279/1000)⟩,
    ⟨areaIndex (0,1,8),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,1),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,3,1) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC040 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,5,8) 7)

def clause0 : Clause := [(rel0.index facts false).getD []]

def rel1 : Relation := (.fan (3,4,1) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (3,1,8) 7)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,1,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨0,2,3,1,8⟩)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨3,0,4,1,8⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨4,0,3,8,9⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨4,3,1,6,7⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨1,3,4,5,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨1,3,7,8,9⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨7,0,3,5,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨8,0,2,3,1⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨8,0,3,4,5⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨8,0,3,1,9⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨8,0,4,7,9⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨8,0,5,1,7⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨8,3,5,1,6⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨8,3,1,7,9⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨9,0,4,7,8⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.quad (4,7,9,8) [6] false)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.fan (0,3,5) 7)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.fan (0,5,9) 7)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.fan (0,1,8) 9)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.fan (0,7,8) 9)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.fan (3,4,8) 9)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.fan (3,1,9) 7)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.fan (3,7,8) 9)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.fan (4,1,8) 6)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨0,3,5,8,9⟩)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.plucker ⟨0,5,1,7,8⟩)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.plucker ⟨1,0,7,8,9⟩)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.plucker ⟨7,0,5,1,8⟩)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.plucker ⟨7,0,1,8,9⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨8,0,1,7,9⟩)

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.plucker ⟨9,0,3,4,7⟩)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.plucker ⟨9,0,5,1,7⟩)

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.fan (0,1,9) 7)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.plucker ⟨7,0,3,8,9⟩)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.plucker ⟨7,0,5,1,9⟩)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.plucker ⟨7,0,5,8,9⟩)

def clause41 : Clause := [(rel41.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 false (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (4,7,9,8) [6] false (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[12, 47, 44],⟨areaIndex (5,7,8),false,(223233/500000)⟩⟩, ⟨.polynomial 1,[9, 36, 28],⟨areaIndex (3,4,7),false,(194851/250000)⟩⟩,
    ⟨.polynomial 2,[7, 37, 20],⟨areaIndex (3,7,8),false,(614137/1000000)⟩⟩, ⟨.polynomial 3,[8, 34, 19],⟨areaIndex (3,1,9),false,(614137/1000000)⟩⟩,
    ⟨.polynomial 4,[56, 49, 55, 54, 17],⟨areaIndex (0,2,8),true,(145169/1000000)⟩⟩, ⟨.polynomial 4,[57, 50, 56, 55, 19],⟨areaIndex (0,3,1),true,(124191/1000000)⟩⟩,
    ⟨.polynomial 5,[58, 40, 0, 48, 16],⟨areaIndex (0,3,8),true,(148529/1000000)⟩⟩, ⟨.polynomial 6,[1, 46, 0, 48, 12],⟨areaIndex (0,3,4),true,(172131/1000000)⟩⟩,
    ⟨.polynomial 7,[0, 29, 57, 46, 15],⟨areaIndex (0,4,9),true,(24607/200000)⟩⟩, ⟨.polynomial 8,[50, 34, 49, 36, 7],⟨areaIndex (4,1,6),true,(46953/500000)⟩⟩,
    ⟨.polynomial 9,[47, 36, 44, 40, 18],⟨areaIndex (5,1,8),true,(29497/200000)⟩⟩, ⟨.polynomial 10,[46, 27, 45, 28, 7],⟨areaIndex (1,7,8),true,(14897/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(14897/125000)⟩, ⟨areaIndex (5,1,8),true,(29497/200000)⟩, ⟨areaIndex (4,1,6),true,(46953/500000)⟩,
    ⟨areaIndex (0,4,9),true,(24607/200000)⟩, ⟨areaIndex (0,3,4),true,(172131/1000000)⟩, ⟨areaIndex (0,3,8),true,(148529/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(124191/1000000)⟩, ⟨areaIndex (0,2,8),true,(145169/1000000)⟩, ⟨areaIndex (3,1,9),false,(614137/1000000)⟩,
    ⟨areaIndex (3,7,8),false,(614137/1000000)⟩, ⟨areaIndex (3,4,7),false,(194851/250000)⟩, ⟨areaIndex (5,7,8),false,(223233/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[59, 44, 56, 48, 11],⟨areaIndex (0,3,7),true,(14529/125000)⟩⟩, ⟨.polynomial 12,[8, 47, 58, 55, 22],⟨areaIndex (0,3,8),true,(175041/1000000)⟩⟩,
    ⟨.polynomial 13,[0, 42, 60, 53, 20],⟨areaIndex (0,4,8),true,(161179/500000)⟩⟩, ⟨.polynomial 14,[1, 31, 58, 49, 26],⟨areaIndex (3,8,9),true,(49373/500000)⟩⟩,
    ⟨.polynomial 15,[1, 31, 59, 39, 20],⟨areaIndex (0,7,8),true,(180407/500000)⟩⟩, ⟨.polynomial 16,[63, 5, 0, 6, 28],⟨areaIndex (5,7,8),true,(16607/100000)⟩⟩,
    ⟨.polynomial 17,[52, 37, 51, 7, 24],⟨areaIndex (1,6,8),true,(140517/1000000)⟩⟩, ⟨.polynomial 18,[53, 34, 3, 7, 16],⟨areaIndex (1,8,9),true,(24851/200000)⟩⟩,
    ⟨.polynomial 19,[11, 35, 63, 42, 24],⟨areaIndex (0,7,9),true,(241221/1000000)⟩⟩, ⟨.polynomial 20,[59, 36, 5, 43, 25],⟨areaIndex (3,7,9),true,(116771/500000)⟩⟩,
    ⟨.polynomial 21,[26],⟨areaIndex (4,7,9),true,(147/500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[60, 53, 12, 26, 25, 24, 23],⟨areaIndex (5,1,9),true,(79293/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,1,9),true,(79293/500000)⟩, ⟨areaIndex (4,7,9),true,(147/500)⟩, ⟨areaIndex (3,7,9),true,(116771/500000)⟩,
    ⟨areaIndex (0,7,9),true,(241221/1000000)⟩, ⟨areaIndex (1,8,9),true,(24851/200000)⟩, ⟨areaIndex (1,6,8),true,(140517/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(16607/100000)⟩, ⟨areaIndex (0,7,8),true,(180407/500000)⟩, ⟨areaIndex (3,8,9),true,(49373/500000)⟩,
    ⟨areaIndex (0,4,8),true,(161179/500000)⟩, ⟨areaIndex (0,3,8),true,(175041/1000000)⟩, ⟨areaIndex (0,3,7),true,(14529/125000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[60, 53, 6, 27, 26, 25, 24],⟨areaIndex (5,7,9),true,(3529/31250)⟩⟩, ⟨.polynomial 22,[12, 72, 61],⟨areaIndex (0,3,5),true,(37779/125000)⟩⟩,
    ⟨.polynomial 0,[38, 73, 8],⟨areaIndex (0,7,8),false,(139849/250000)⟩⟩, ⟨.polynomial 0,[39, 74, 10],⟨areaIndex (5,7,8),false,(91163/250000)⟩⟩,
    ⟨.polynomial 23,[75, 7, 3],⟨areaIndex (0,5,9),true,(447149/1000000)⟩⟩, ⟨.polynomial 24,[40, 72, 9],⟨areaIndex (0,1,9),false,(601211/1000000)⟩⟩,
    ⟨.polynomial 25,[9, 73, 45],⟨areaIndex (0,7,8),true,(427221/1000000)⟩⟩, ⟨.polynomial 25,[4, 74, 46],⟨areaIndex (0,7,9),false,(93349/250000)⟩⟩,
    ⟨.polynomial 26,[39, 70, 16],⟨areaIndex (4,8,9),false,(74627/500000)⟩⟩, ⟨.polynomial 3,[38, 17, 13],⟨areaIndex (3,1,9),false,(36071/62500)⟩⟩,
    ⟨.polynomial 27,[0, 69, 51],⟨areaIndex (3,7,9),false,(12223/31250)⟩⟩, ⟨.polynomial 28,[13, 19, 50],⟨areaIndex (3,7,8),true,(53161/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(53161/125000)⟩, ⟨areaIndex (3,7,9),false,(12223/31250)⟩, ⟨areaIndex (3,1,9),false,(36071/62500)⟩,
    ⟨areaIndex (4,8,9),false,(74627/500000)⟩, ⟨areaIndex (0,7,9),false,(93349/250000)⟩, ⟨areaIndex (0,7,8),true,(427221/1000000)⟩,
    ⟨areaIndex (0,1,9),false,(601211/1000000)⟩, ⟨areaIndex (0,5,9),true,(447149/1000000)⟩, ⟨areaIndex (5,7,8),false,(91163/250000)⟩,
    ⟨areaIndex (0,7,8),false,(139849/250000)⟩, ⟨areaIndex (0,3,5),true,(37779/125000)⟩, ⟨areaIndex (5,7,9),true,(3529/31250)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 29,[26, 60, 17],⟨areaIndex (4,1,8),true,(327423/1000000)⟩⟩, ⟨.polynomial 4,[89, 82, 88, 23, 50],⟨areaIndex (0,2,8),true,(160303/1000000)⟩⟩,
    ⟨.polynomial 30,[12, 81, 24, 9, 50],⟨areaIndex (0,3,9),true,(129971/1000000)⟩⟩, ⟨.polynomial 31,[87, 8, 86, 84, 51],⟨areaIndex (0,1,7),true,(127401/1000000)⟩⟩,
    ⟨.polynomial 32,[0, 20, 85, 57, 10],⟨areaIndex (1,7,8),true,(133683/1000000)⟩⟩, ⟨.polynomial 9,[78, 4, 75, 71, 49],⟨areaIndex (5,1,8),true,(161479/1000000)⟩⟩,
    ⟨.polynomial 11,[89, 6, 11, 78, 14],⟨areaIndex (0,3,7),true,(217421/1000000)⟩⟩, ⟨.polynomial 33,[90, 2, 12, 63, 15],⟨areaIndex (0,1,7),true,(143051/1000000)⟩⟩,
    ⟨.polynomial 34,[0, 59, 13, 61, 12],⟨areaIndex (1,7,8),true,(71017/500000)⟩⟩, ⟨.polynomial 12,[7, 79, 90, 87, 54],⟨areaIndex (0,3,8),true,(46541/250000)⟩⟩,
    ⟨.polynomial 14,[0, 26, 89, 80, 57],⟨areaIndex (3,8,9),true,(107119/1000000)⟩⟩, ⟨.polynomial 16,[93, 2, 16, 5, 58],⟨areaIndex (5,7,8),true,(204723/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(204723/1000000)⟩, ⟨areaIndex (3,8,9),true,(107119/1000000)⟩, ⟨areaIndex (0,3,8),true,(46541/250000)⟩,
    ⟨areaIndex (1,7,8),true,(71017/500000)⟩, ⟨areaIndex (0,1,7),true,(143051/1000000)⟩, ⟨areaIndex (0,3,7),true,(217421/1000000)⟩,
    ⟨areaIndex (5,1,8),true,(161479/1000000)⟩, ⟨areaIndex (1,7,8),true,(133683/1000000)⟩, ⟨areaIndex (0,1,7),true,(127401/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(129971/1000000)⟩, ⟨areaIndex (0,2,8),true,(160303/1000000)⟩, ⟨areaIndex (4,1,8),true,(327423/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 35,[93, 63, 91, 3, 21],⟨areaIndex (1,8,9),true,(138991/1000000)⟩⟩, ⟨.polynomial 36,[10, 26, 28, 87, 14],⟨areaIndex (0,4,9),true,(19381/125000)⟩⟩,
    ⟨.polynomial 19,[0, 65, 93, 27, 17],⟨areaIndex (0,7,9),true,(279801/1000000)⟩⟩, ⟨.polynomial 37,[22, 68, 0, 27, 21],⟨areaIndex (5,7,9),true,(142973/1000000)⟩⟩,
    ⟨.polynomial 20,[90, 67, 5, 29, 19],⟨areaIndex (3,7,9),true,(5379/20000)⟩⟩, ⟨.polynomial 21,[20],⟨areaIndex (4,7,9),true,(149873/500000)⟩⟩,
    ⟨.polynomial 22,[11, 101, 90],⟨areaIndex (0,3,5),true,(403421/1000000)⟩⟩, ⟨.polynomial 0,[67, 102, 7],⟨areaIndex (0,7,8),false,(520743/1000000)⟩⟩,
    ⟨.polynomial 0,[68, 103, 25],⟨areaIndex (5,7,8),false,(59649/200000)⟩⟩, ⟨.polynomial 23,[104, 6, 5],⟨areaIndex (0,5,9),true,(257887/500000)⟩⟩,
    ⟨.polynomial 24,[69, 101, 9],⟨areaIndex (0,1,9),false,(23459/40000)⟩⟩, ⟨.polynomial 38,[0, 8, 76],⟨areaIndex (0,1,7),false,(106837/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(106837/500000)⟩, ⟨areaIndex (0,1,9),false,(23459/40000)⟩, ⟨areaIndex (0,5,9),true,(257887/500000)⟩,
    ⟨areaIndex (5,7,8),false,(59649/200000)⟩, ⟨areaIndex (0,7,8),false,(520743/1000000)⟩, ⟨areaIndex (0,3,5),true,(403421/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(149873/500000)⟩, ⟨areaIndex (3,7,9),true,(5379/20000)⟩, ⟨areaIndex (5,7,9),true,(142973/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(279801/1000000)⟩, ⟨areaIndex (0,4,9),true,(19381/125000)⟩, ⟨areaIndex (1,8,9),true,(138991/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 25,[9, 103, 75],⟨areaIndex (0,7,8),true,(465801/1000000)⟩⟩, ⟨.polynomial 25,[5, 104, 76],⟨areaIndex (0,7,9),false,(334743/1000000)⟩⟩,
    ⟨.polynomial 26,[69, 100, 15],⟨areaIndex (4,8,9),false,(140881/1000000)⟩⟩, ⟨.polynomial 2,[68, 98, 18],⟨areaIndex (3,7,8),false,(565103/1000000)⟩⟩,
    ⟨.polynomial 28,[11, 17, 79],⟨areaIndex (3,7,8),true,(469069/1000000)⟩⟩, ⟨.polynomial 30,[10, 108, 19, 7, 77],⟨areaIndex (0,3,9),true,(81577/500000)⟩⟩,
    ⟨.polynomial 11,[113, 1, 5, 102, 9],⟨areaIndex (0,3,7),true,(58303/200000)⟩⟩, ⟨.polynomial 39,[5, 3, 0, 82, 6],⟨areaIndex (3,7,9),false,(347903/1000000)⟩⟩,
    ⟨.polynomial 40,[115, 85, 17, 88, 8],⟨areaIndex (5,7,9),true,(81129/500000)⟩⟩, ⟨.polynomial 41,[116, 84, 8, 0, 12],⟨areaIndex (0,7,9),true,(56483/200000)⟩⟩,
    ⟨.polynomial 36,[4, 16, 0, 108, 2],⟨areaIndex (0,4,9),true,(3376/15625)⟩⟩, ⟨.polynomial 19,[0, 86, 114, 17, 8],⟨areaIndex (0,7,9),true,(170251/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(170251/500000)⟩, ⟨areaIndex (0,4,9),true,(3376/15625)⟩, ⟨areaIndex (0,7,9),true,(56483/200000)⟩,
    ⟨areaIndex (5,7,9),true,(81129/500000)⟩, ⟨areaIndex (3,7,9),false,(347903/1000000)⟩, ⟨areaIndex (0,3,7),true,(58303/200000)⟩,
    ⟨areaIndex (0,3,9),true,(81577/500000)⟩, ⟨areaIndex (3,7,8),true,(469069/1000000)⟩, ⟨areaIndex (3,7,8),false,(565103/1000000)⟩,
    ⟨areaIndex (4,8,9),false,(140881/1000000)⟩, ⟨areaIndex (0,7,9),false,(334743/1000000)⟩, ⟨areaIndex (0,7,8),true,(465801/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hx := p.domain.area_vars
  have hseeds := seeds_hold p hs
  have hrel := clauses_hold p hs
  have hb0 := replay_sound hs hx hrel hseeds areaSteps0_checked
  have hb1 := replay_sound hs hx hrel hb0 areaSteps1_checked
  have hb2 := replay_sound hs hx hrel hb1 areaSteps2_checked
  have hb3 := replay_sound hs hx hrel hb2 areaSteps3_checked
  have hb4 := replay_sound hs hx hrel hb3 areaSteps4_checked
  have hb5 := replay_sound hs hx hrel hb4 areaSteps5_checked
  exact false_of_endpoints (l := 0) (u := 10)
    (index := areaIndex (0,7,9)) (low := (170251/500000)) (high := (334743/1000000)) hb5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmpmppmmmpm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
