module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppppmmpppmpmpmm

/-! Scalar-area row `rppppmmpppmpmpmm` of the six-contact IIRR proof. -/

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


namespace rppppmmpppmpmpmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩,
    ⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩,
    ⟨areaIndex (0,5,9),false,(182980310857/252545969500)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩,
    ⟨areaIndex (0,3,5),false,(77/125)⟩, ⟨areaIndex (0,2,5),false,(2063683/4437500)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,6,9),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
    ⟨areaIndex (0,5,8),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(347/500)⟩,
    ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
    ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC050 p),
    cap_seed hs (0,5,9) false ((182980310857/252545969500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC058 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC034 p),
    cap_seed hs (0,2,5) true ((2063683/4437500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cost_seed p.domain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,5) 7)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,8) 9)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (0,5,9) 7)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (4,5,8) 9)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.plucker ⟨0,2,3,5,8⟩)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨0,4,5,7,9⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨5,0,6,7,9⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨5,0,6,8,9⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨7,0,5,6,9⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨8,0,2,3,4⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.quad (0,3,8,4) [7, 9] true)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.fan (0,4,5) 6)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.fan (0,4,9) 7)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.fan (2,4,8) 9)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.fan (5,7,9) 6)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨0,2,3,5,9⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨0,2,4,5,8⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨0,2,4,7,9⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨0,3,4,7,9⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨0,4,5,8,9⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨0,4,7,8,9⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨4,2,5,1,8⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨5,0,2,4,7⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨7,0,4,5,9⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨0,2,3,5,7⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨0,2,3,7,8⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨0,2,4,7,8⟩)

def clause29 : Clause := [(rel29.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,3,8,4) [7, 9] true (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[13, 40, 25],⟨areaIndex (0,5,7),false,(17441/62500)⟩⟩, ⟨.polynomial 1,[12, 30, 20],⟨areaIndex (0,4,9),false,(269733/500000)⟩⟩,
    ⟨.polynomial 2,[11, 36, 32],⟨areaIndex (5,7,9),false,(538543/1000000)⟩⟩, ⟨.polynomial 3,[8, 22, 17],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩,
    ⟨.polynomial 4,[46, 37, 45, 43, 16],⟨areaIndex (0,2,8),true,(146897/1000000)⟩⟩, ⟨.polynomial 5,[43, 35, 41, 37, 4],⟨areaIndex (0,4,9),true,(81067/250000)⟩⟩,
    ⟨.polynomial 5,[44, 36, 42, 38, 4],⟨areaIndex (0,5,7),true,(83869/500000)⟩⟩, ⟨.polynomial 6,[0, 23, 39, 25, 4],⟨areaIndex (0,5,6),true,(148811/1000000)⟩⟩,
    ⟨.polynomial 7,[0, 22, 40, 25, 18],⟨areaIndex (5,6,9),true,(47883/500000)⟩⟩, ⟨.polynomial 8,[40, 24, 39, 27, 8],⟨areaIndex (6,7,9),true,(4959/40000)⟩⟩,
    ⟨.polynomial 9,[5, 33, 45, 38, 18],⟨areaIndex (0,3,8),true,(162289/1000000)⟩⟩, ⟨.polynomial 10,[22, 17, 0, 30, 34],⟨areaIndex (0,8,9),false,(348941/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(348941/1000000)⟩, ⟨areaIndex (0,3,8),true,(162289/1000000)⟩, ⟨areaIndex (6,7,9),true,(4959/40000)⟩,
    ⟨areaIndex (5,6,9),true,(47883/500000)⟩, ⟨areaIndex (0,5,6),true,(148811/1000000)⟩, ⟨areaIndex (0,5,7),true,(83869/500000)⟩,
    ⟨areaIndex (0,4,9),true,(81067/250000)⟩, ⟨areaIndex (0,2,8),true,(146897/1000000)⟩, ⟨areaIndex (4,5,9),false,(23607/50000)⟩,
    ⟨areaIndex (5,7,9),false,(538543/1000000)⟩, ⟨areaIndex (0,4,9),false,(269733/500000)⟩, ⟨areaIndex (0,5,7),false,(17441/62500)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[6, 26, 44, 31, 8],⟨areaIndex (0,8,9),true,(200573/1000000)⟩⟩, ⟨.polynomial 11,[7, 27, 45, 32, 1],⟨areaIndex (4,5,9),true,(271389/1000000)⟩⟩,
    ⟨.polynomial 12,[41, 33, 38, 36, 20],⟨areaIndex (2,4,9),true,(279/2500)⟩⟩, ⟨.polynomial 13,[22],⟨areaIndex (0,3,4),true,(403/1000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,3, false⟩,[0, 5, 19, 18, 17, 16],⟨areaIndex (0,3,9),true,(154169/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[6, 28, 20, 19, 18, 17],⟨areaIndex (0,8,9),false,(285497/1000000)⟩⟩,
    ⟨.polynomial 0,[58, 11, 43],⟨areaIndex (0,2,5),true,(176869/500000)⟩⟩, ⟨.polynomial 14,[56, 11, 39],⟨areaIndex (0,4,5),true,(334811/1000000)⟩⟩,
    ⟨.polynomial 1,[31, 7, 39],⟨areaIndex (0,4,9),false,(431893/1000000)⟩⟩, ⟨.polynomial 15,[0, 57, 51],⟨areaIndex (4,7,9),false,(245893/1000000)⟩⟩,
    ⟨.polynomial 16,[7, 46, 41],⟨areaIndex (2,4,8),true,(186/625)⟩⟩, ⟨.polynomial 3,[9, 42, 37],⟨areaIndex (4,5,8),true,(457389/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(457389/1000000)⟩, ⟨areaIndex (2,4,8),true,(186/625)⟩, ⟨areaIndex (4,7,9),false,(245893/1000000)⟩,
    ⟨areaIndex (0,4,9),false,(431893/1000000)⟩, ⟨areaIndex (0,4,5),true,(334811/1000000)⟩, ⟨areaIndex (0,2,5),true,(176869/500000)⟩,
    ⟨areaIndex (0,8,9),false,(285497/1000000)⟩, ⟨areaIndex (0,3,9),true,(154169/1000000)⟩, ⟨areaIndex (0,3,4),true,(403/1000)⟩,
    ⟨areaIndex (2,4,9),true,(279/2500)⟩, ⟨areaIndex (4,5,9),true,(271389/1000000)⟩, ⟨areaIndex (0,8,9),true,(200573/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 17,[42, 15, 14],⟨areaIndex (5,7,9),true,(312741/1000000)⟩⟩, ⟨.polynomial 4,[67, 58, 6, 14, 37],⟨areaIndex (0,2,8),true,(19797/100000)⟩⟩,
    ⟨.polynomial 18,[68, 58, 7, 9, 38],⟨areaIndex (0,2,9),true,(193307/1000000)⟩⟩, ⟨.polynomial 19,[8, 62, 1, 7, 37],⟨areaIndex (0,2,4),true,(5952/15625)⟩⟩,
    ⟨.polynomial 20,[0, 58, 1, 64, 7],⟨areaIndex (0,2,7),true,(2473/20000)⟩⟩, ⟨.polynomial 21,[13, 59, 12, 65, 8],⟨areaIndex (0,3,7),true,(4799/40000)⟩⟩,
    ⟨.polynomial 5,[10, 60, 66, 62, 9],⟨areaIndex (0,5,7),true,(44307/200000)⟩⟩, ⟨.polynomial 5,[10, 30, 67, 63, 61],⟨areaIndex (0,4,5),false,(30097/50000)⟩⟩,
    ⟨.polynomial 22,[67, 64, 11, 42, 14],⟨areaIndex (0,4,5),true,(448853/1000000)⟩⟩, ⟨.polynomial 22,[68, 65, 12, 43, 1],⟨areaIndex (0,8,9),true,(26611/125000)⟩⟩,
    ⟨.polynomial 23,[70, 0, 69, 64, 13],⟨areaIndex (0,7,8),true,(195281/1000000)⟩⟩, ⟨.polynomial 24,[61, 11, 12, 56, 39],⟨areaIndex (2,4,5),true,(470573/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(470573/1000000)⟩, ⟨areaIndex (0,7,8),true,(195281/1000000)⟩, ⟨areaIndex (0,8,9),true,(26611/125000)⟩,
    ⟨areaIndex (0,4,5),true,(448853/1000000)⟩, ⟨areaIndex (0,4,5),false,(30097/50000)⟩, ⟨areaIndex (0,5,7),true,(44307/200000)⟩,
    ⟨areaIndex (0,3,7),true,(4799/40000)⟩, ⟨areaIndex (0,2,7),true,(2473/20000)⟩, ⟨areaIndex (0,2,4),true,(5952/15625)⟩,
    ⟨areaIndex (0,2,9),true,(193307/1000000)⟩, ⟨areaIndex (0,2,8),true,(19797/100000)⟩, ⟨areaIndex (5,7,9),true,(312741/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 25,[3, 61, 5, 0, 49],⟨areaIndex (4,5,7),true,(313923/1000000)⟩⟩, ⟨.polynomial 26,[73, 12, 67, 0, 15],⟨areaIndex (0,5,7),true,(59253/250000)⟩⟩,
    ⟨.polynomial 9,[12, 61, 73, 66, 46],⟨areaIndex (0,3,8),true,(184203/1000000)⟩⟩, ⟨.polynomial 0,[10, 1, 64],⟨areaIndex (0,2,5),true,(226831/500000)⟩⟩,
    ⟨.polynomial 0,[53, 2, 65],⟨areaIndex (0,2,7),false,(33761/250000)⟩⟩, ⟨.polynomial 27,[83, 3, 1, 11, 53],⟨areaIndex (0,2,7),true,(124139/1000000)⟩⟩,
    ⟨.polynomial 27,[1, 54, 84, 4, 2],⟨areaIndex (0,3,7),false,(134781/1000000)⟩⟩, ⟨.polynomial 28,[85, 8, 1, 4, 0],⟨areaIndex (0,2,8),true,(76101/250000)⟩⟩,
    ⟨.polynomial 19,[4, 79, 0, 11, 54],⟨areaIndex (0,2,4),true,(55161/100000)⟩⟩, ⟨.polynomial 29,[0, 10, 1, 81, 56],⟨areaIndex (0,2,7),true,(37501/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(37501/200000)⟩, ⟨areaIndex (0,2,4),true,(55161/100000)⟩, ⟨areaIndex (0,2,8),true,(76101/250000)⟩,
    ⟨areaIndex (0,3,7),false,(134781/1000000)⟩, ⟨areaIndex (0,2,7),true,(124139/1000000)⟩, ⟨areaIndex (0,2,7),false,(33761/250000)⟩,
    ⟨areaIndex (0,2,5),true,(226831/500000)⟩, ⟨areaIndex (0,3,8),true,(184203/1000000)⟩, ⟨areaIndex (0,5,7),true,(59253/250000)⟩,
    ⟨areaIndex (4,5,7),true,(313923/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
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
  exact false_of_endpoints (l := 0) (u := 5)
    (index := areaIndex (0,2,7)) (low := (37501/200000)) (high := (33761/250000)) hb3
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppppmmpppmpmpmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
