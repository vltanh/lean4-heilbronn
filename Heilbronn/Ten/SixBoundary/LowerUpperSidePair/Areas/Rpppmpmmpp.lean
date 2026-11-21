module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rpppmpmmpp

/-! Scalar-area row `rpppmpmmpp` of the six-contact BIRR proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperSidePair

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
open UpperPairSidePair (cost_seed cap_seed zero_seed equation_clause quad_cost_clause signed_clause)
open UpperPairSidePair.ScalarTrace

namespace rpppmpmmpp

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (3,5,8),false,(1052914223723/1789046875000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩,
    ⟨areaIndex (2,1,8),false,(1061616851941/1144990000000)⟩, ⟨areaIndex (2,5,9),false,(87073/110000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩,
    ⟨areaIndex (0,8,9),false,(251612522939/806545268375)⟩, ⟨areaIndex (0,6,8),false,(26471051/49308875)⟩, ⟨areaIndex (0,1,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,5,9),false,(182980310857/252545969500)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,6),false,(4160554973356841/9056551012239500)⟩,
    ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩,
    ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (5,1,6),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩,
    ⟨areaIndex (3,1,9),true,(279/1000)⟩, ⟨areaIndex (3,1,8),true,(279/1000)⟩, ⟨areaIndex (3,1,6),true,(93/1000)⟩,
    ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,1,9),true,(347/500)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,1),true,(279/1000)⟩, ⟨areaIndex (0,6,9),true,(279/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(347/500)⟩,
    ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(279/1000)⟩,
    ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (3,5,8) false ((1052914223723/1789046875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,1,8) false ((1061616851941/1144990000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (2,5,9) false ((87073/110000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC051 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,8,9) true ((251612522939/806545268375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC044 p),
    cap_seed hs (0,6,8) false ((26471051/49308875)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC065 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (0,5,9) false ((182980310857/252545969500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC055 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,4,6) true ((4160554973356841/9056551012239500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC064 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cost_seed p.originalDomain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,7) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,5) 7)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,5,9) 6)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (0,6,8) 7)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,4,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (4,5,8) 9)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨0,2,3,1,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨0,2,3,1,9⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨0,4,5,6,8⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨0,4,5,7,9⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨0,5,1,6,9⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨0,5,1,7,9⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨2,3,1,8,9⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨4,0,5,1,6⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨4,0,5,6,7⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨5,0,4,1,8⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨5,0,4,7,8⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨1,0,3,6,8⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨1,0,3,6,9⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨6,0,5,1,9⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨7,0,4,5,8⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨7,0,4,1,8⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨7,0,5,6,8⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨7,4,1,6,8⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨8,0,2,3,5⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨8,0,3,4,5⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨8,0,5,1,6⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨9,0,2,3,5⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.affine (0,4,5,9))

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.affine (0,4,8,9))

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.affine (0,5,6,7))

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.affine (0,1,6,7))

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.affine (0,1,7,8))

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.affine (0,6,7,8))

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.fan (0,5,8) 6)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.plucker ⟨0,4,5,7,8⟩)

def clause37 : Clause := [(rel37.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (_p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[13, 49, 44],⟨areaIndex (4,5,7),false,(384997/1000000)⟩⟩, ⟨.polynomial 1,[10, 46, 39],⟨areaIndex (5,6,9),false,(352543/1000000)⟩⟩,
    ⟨.polynomial 2,[9, 41, 17],⟨areaIndex (0,7,8),false,(175421/500000)⟩⟩, ⟨.polynomial 3,[5, 35, 25],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩,
    ⟨.polynomial 4,[4, 26, 22],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩, ⟨.polynomial 5,[60, 46, 59, 58, 19],⟨areaIndex (0,2,8),true,(145169/1000000)⟩⟩,
    ⟨.polynomial 6,[61, 46, 60, 58, 20],⟨areaIndex (0,2,9),true,(145169/1000000)⟩⟩, ⟨.polynomial 7,[57, 50, 55, 52, 20],⟨areaIndex (0,6,8),true,(145029/500000)⟩⟩,
    ⟨.polynomial 8,[57, 50, 55, 52, 21],⟨areaIndex (0,7,9),true,(7471/62500)⟩⟩, ⟨.polynomial 9,[55, 47, 54, 49, 18],⟨areaIndex (0,1,6),true,(124891/1000000)⟩⟩,
    ⟨.polynomial 10,[56, 1, 54, 50, 19],⟨areaIndex (0,1,7),true,(141291/500000)⟩⟩, ⟨.polynomial 11,[48, 45, 47, 46, 14],⟨areaIndex (2,3,9),true,(19519/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,9),true,(19519/200000)⟩, ⟨areaIndex (0,1,7),true,(141291/500000)⟩, ⟨areaIndex (0,1,6),true,(124891/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(7471/62500)⟩, ⟨areaIndex (0,6,8),true,(145029/500000)⟩, ⟨areaIndex (0,2,9),true,(145169/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(145169/1000000)⟩, ⟨areaIndex (4,5,9),false,(23607/50000)⟩, ⟨areaIndex (3,8,9),false,(146261/1000000)⟩,
    ⟨areaIndex (0,7,8),false,(175421/500000)⟩, ⟨areaIndex (5,6,9),false,(352543/1000000)⟩, ⟨areaIndex (4,5,7),false,(384997/1000000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[63, 36, 62, 38, 24],⟨areaIndex (4,5,6),true,(110559/1000000)⟩⟩, ⟨.polynomial 13,[24, 12, 62, 0, 64],⟨areaIndex (4,6,7),false,(60009/250000)⟩⟩,
    ⟨.polynomial 14,[60, 39, 57, 40, 27],⟨areaIndex (5,1,8),true,(7471/62500)⟩⟩, ⟨.polynomial 15,[25, 14, 59, 40, 66],⟨areaIndex (5,7,8),false,(170941/500000)⟩⟩,
    ⟨.polynomial 16,[6, 44, 57, 45, 30],⟨areaIndex (1,6,8),true,(197127/1000000)⟩⟩, ⟨.polynomial 17,[7, 44, 57, 46, 31],⟨areaIndex (1,6,9),true,(197127/1000000)⟩⟩,
    ⟨.polynomial 18,[63, 0, 56, 39, 16],⟨areaIndex (0,1,6),true,(125601/1000000)⟩⟩, ⟨.polynomial 19,[68, 38, 63, 42, 18],⟨areaIndex (0,7,8),true,(224651/1000000)⟩⟩,
    ⟨.polynomial 20,[69, 36, 9, 43, 17],⟨areaIndex (4,1,7),true,(249369/1000000)⟩⟩, ⟨.polynomial 21,[65, 36, 1, 41, 5],⟨areaIndex (0,6,7),true,(34251/250000)⟩⟩,
    ⟨.polynomial 22,[1, 37, 45, 39, 8],⟨areaIndex (1,7,8),true,(25589/125000)⟩⟩, ⟨.polynomial 23,[17, 54, 66, 59, 28],⟨areaIndex (0,3,8),true,(117197/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(117197/1000000)⟩, ⟨areaIndex (1,7,8),true,(25589/125000)⟩, ⟨areaIndex (0,6,7),true,(34251/250000)⟩,
    ⟨areaIndex (4,1,7),true,(249369/1000000)⟩, ⟨areaIndex (0,7,8),true,(224651/1000000)⟩, ⟨areaIndex (0,1,6),true,(125601/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(197127/1000000)⟩, ⟨areaIndex (1,6,8),true,(197127/1000000)⟩, ⟨areaIndex (5,7,8),false,(170941/500000)⟩,
    ⟨areaIndex (5,1,8),true,(7471/62500)⟩, ⟨areaIndex (4,6,7),false,(60009/250000)⟩, ⟨areaIndex (4,5,6),true,(110559/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 24,[0, 49, 67, 57, 25],⟨areaIndex (0,4,8),true,(76911/200000)⟩⟩, ⟨.polynomial 25,[0, 43, 68, 47, 25],⟨areaIndex (0,8,9),true,(152407/1000000)⟩⟩,
    ⟨.polynomial 26,[69, 9, 18, 11, 34],⟨areaIndex (5,6,8),true,(26189/125000)⟩⟩, ⟨.polynomial 27,[20, 57, 69, 15, 31],⟨areaIndex (0,3,9),true,(136731/1000000)⟩⟩,
    ⟨.polynomial 28,[0, 50, 2, 60, 24],⟨areaIndex (0,4,9),true,(22981/125000)⟩⟩, ⟨.polynomial 29,[0, 47, 71, 51, 24],⟨areaIndex (0,8,9),true,(86457/500000)⟩⟩,
    ⟨.polynomial 29,[1, 48, 72, 52, 36],⟨areaIndex (4,5,9),true,(261697/1000000)⟩⟩, ⟨.polynomial 30,[44, 73, 0],⟨areaIndex (0,4,9),true,(1987/10000)⟩⟩,
    ⟨.polynomial 31,[0, 2, 54],⟨areaIndex (0,4,8),true,(232307/500000)⟩⟩, ⟨.polynomial 32,[78, 11, 53],⟨areaIndex (0,5,7),true,(80751/250000)⟩⟩,
    ⟨.polynomial 33,[15, 12, 51],⟨areaIndex (0,1,7),true,(71121/200000)⟩⟩, ⟨.polynomial 34,[0, 43, 12],⟨areaIndex (0,7,8),false,(258149/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(258149/1000000)⟩, ⟨areaIndex (0,1,7),true,(71121/200000)⟩, ⟨areaIndex (0,5,7),true,(80751/250000)⟩,
    ⟨areaIndex (0,4,8),true,(232307/500000)⟩, ⟨areaIndex (0,4,9),true,(1987/10000)⟩, ⟨areaIndex (4,5,9),true,(261697/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(86457/500000)⟩, ⟨areaIndex (0,4,9),true,(22981/125000)⟩, ⟨areaIndex (0,3,9),true,(136731/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(26189/125000)⟩, ⟨areaIndex (0,8,9),true,(152407/1000000)⟩, ⟨areaIndex (0,4,8),true,(76911/200000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 35,[14, 16, 51],⟨areaIndex (0,6,8),true,(90931/200000)⟩⟩, ⟨.polynomial 36,[82, 0, 10],⟨areaIndex (0,5,8),true,(757167/1000000)⟩⟩,
    ⟨.polynomial 37,[87, 0, 5, 4, 2],⟨areaIndex (0,4,5),true,(427057/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(427057/500000)⟩, ⟨areaIndex (0,5,8),true,(757167/1000000)⟩, ⟨areaIndex (0,6,8),true,(90931/200000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

theorem excluded (p : Setting a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hx := p.originalDomain.area_vars
  have hseeds := seeds_hold p hs
  have hrel := clauses_hold p hs
  have hb0 := replay_sound hs hx hrel hseeds areaSteps0_checked
  have hb1 := replay_sound hs hx hrel hb0 areaSteps1_checked
  have hb2 := replay_sound hs hx hrel hb1 areaSteps2_checked
  have hb3 := replay_sound hs hx hrel hb2 areaSteps3_checked
  exact false_of_endpoints (l := 0) (u := 52)
    (index := areaIndex (0,4,5)) (low := (427057/500000)) (high := (34759349289/45917449000)) hb3
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rpppmpmmpp

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
