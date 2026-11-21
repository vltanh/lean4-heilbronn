module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(201211/500000)), ((206651/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(87531/100000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(881851/1000000)), ((119863/1000000),(683183/1000000)), ((21133/200000),(393461/500000)), ((264237/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(374243/500000))]

def facts : List SFact :=
  [Bracket.fact (0,1,2) true, Bracket.fact (0,1,9) true, Bracket.fact (0,1,3) true,
   Bracket.fact (0,1,4) true, Bracket.fact (0,1,5) true, Bracket.fact (0,2,9) true,
   Bracket.fact (0,2,3) true, Bracket.fact (0,2,4) true, Bracket.fact (0,2,5) true,
   Bracket.fact (0,3,9) false, Bracket.fact (0,4,9) false, Bracket.fact (0,5,9) false,
   Bracket.fact (0,3,4) true, Bracket.fact (0,3,5) true, Bracket.fact (0,4,5) true,
   Bracket.fact (1,2,9) true, Bracket.fact (1,2,3) true, Bracket.fact (1,2,4) true,
   Bracket.fact (1,2,5) true, Bracket.fact (1,3,9) false, Bracket.fact (1,4,9) false,
   Bracket.fact (1,5,9) false, Bracket.fact (1,3,4) true, Bracket.fact (1,3,5) true,
   Bracket.fact (1,4,5) true, Bracket.fact (2,3,9) false, Bracket.fact (2,4,9) false,
   Bracket.fact (2,5,9) false, Bracket.fact (2,3,4) true, Bracket.fact (2,3,5) true,
   Bracket.fact (2,4,5) true, Bracket.fact (3,4,9) true, Bracket.fact (3,5,9) true,
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,7) true,
   Bracket.fact (1,2,7) true, Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true,
   Bracket.fact (3,4,7) true, Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false,
   Bracket.fact (2,5,7) false, Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true,
   Bracket.fact (1,2,8) true, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true,
   Bracket.fact (3,4,8) true, Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false,
   Bracket.fact (2,5,8) false, Bracket.fact (2,3,8) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(480781457/500000000)⟩, ⟨areaIndex (2,3,4),false,(865697549/1000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480781457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865697549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .affine (2,4,5,8)

def clause3 : Clause := [(relation3.index facts true).getD []]

def terms4 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause4 : Clause := [(terms4.index facts).getD []]

theorem clause4_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause4).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms4,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms5 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause5 : Clause := [(terms5.index facts).getD []]

theorem clause5_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause5).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms5 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms5,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation6 : Relation := .fan (2,3,4) 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .fan (2,3,8) 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .fan (2,4,5) 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .fan (3,5,7) 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   clause4_holds S hs,
   clause5_holds S hs,
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 19, 13],⟨areaIndex (3,5,7),false,(775563/1000000)⟩⟩, .regular ⟨.polynomial 1,[21, 16, 20, 17, 2],⟨areaIndex (2,5,7),true,(104527/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[22, 5, 0, 10, 1],⟨areaIndex (2,5,8),true,(95753/1000000)⟩⟩, .regular ⟨.polynomial 3,[17, 0, 8],⟨areaIndex (2,4,5),true,(281753/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[14],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 4,[25],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 5,[2],⟨areaIndex (2,3,4),false,(718247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[9, 18, 29, 32, 31, 28, 16],⟨areaIndex (3,4,7),true,(2857/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[10, 19, 30, 33, 31, 26, 14],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 1, 24, 28, 29, 5],⟨areaIndex (2,5,7),true,(63171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 2, 25, 29, 5, 20],⟨areaIndex (3,5,7),false,(330039/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[0, 14, 2, 19, 31, 1],⟨areaIndex (2,5,8),true,(115579/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(115579/1000000)⟩, ⟨areaIndex (3,5,7),false,(330039/500000)⟩, ⟨areaIndex (2,5,7),true,(63171/500000)⟩,
   ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (3,4,7),true,(2857/20000)⟩, ⟨areaIndex (2,3,4),false,(718247/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,5),true,(281753/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(95753/1000000)⟩, ⟨areaIndex (2,5,7),true,(104527/1000000)⟩, ⟨areaIndex (3,5,7),false,(775563/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 6,[31, 27, 4],⟨areaIndex (2,3,4),true,(6577/20000)⟩⟩, .regular ⟨.polynomial 7,[32, 25, 4],⟨areaIndex (2,3,8),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 8,[28, 2, 19],⟨areaIndex (2,4,5),true,(301579/1000000)⟩⟩, .regular ⟨.polynomial 1,[35, 30, 34, 0, 8],⟨areaIndex (2,5,7),true,(128909/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[36, 25, 33, 26, 9],⟨areaIndex (3,5,9),true,(50951/500000)⟩⟩, .regular ⟨.polynomial 2,[37, 20, 1, 25, 6],⟨areaIndex (2,5,8),true,(115941/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[32, 0, 23],⟨areaIndex (2,4,5),true,(301941/1000000)⟩⟩, .regular ⟨.polynomial 5,[6],⟨areaIndex (2,4,5),false,(13423/20000)⟩⟩,
   .regular ⟨.polynomial 5,[1],⟨areaIndex (2,3,4),false,(698059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[23, 32, 43, 46, 45, 8, 30],⟨areaIndex (3,4,7),true,(14953/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[24, 33, 44, 47, 45, 8, 28],⟨areaIndex (3,7,8),true,(24253/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 1, 38, 42, 43, 4],⟨areaIndex (2,5,7),true,(26537/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(26537/200000)⟩, ⟨areaIndex (3,7,8),true,(24253/200000)⟩, ⟨areaIndex (3,4,7),true,(14953/100000)⟩,
   ⟨areaIndex (2,3,4),false,(698059/1000000)⟩, ⟨areaIndex (2,4,5),false,(13423/20000)⟩, ⟨areaIndex (2,4,5),true,(301941/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(115941/1000000)⟩, ⟨areaIndex (3,5,9),true,(50951/500000)⟩, ⟨areaIndex (2,5,7),true,(128909/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(301579/1000000)⟩, ⟨areaIndex (2,3,8),true,(12157/40000)⟩, ⟨areaIndex (2,3,4),true,(6577/20000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 2, 39, 43, 19, 34],⟨areaIndex (3,5,7),false,(652937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 3, 40, 44, 5, 19],⟨areaIndex (4,5,7),false,(16659/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 29, 3, 34, 46, 2],⟨areaIndex (2,5,8),true,(117747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[1, 30, 31, 32, 36, 10, 34],⟨areaIndex (3,8,9),true,(94553/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 43, 6],⟨areaIndex (2,3,4),true,(33553/100000)⟩⟩, .regular ⟨.polynomial 7,[48, 41, 6],⟨areaIndex (2,3,8),true,(61453/200000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 3, 35],⟨areaIndex (2,4,5),true,(303747/1000000)⟩⟩, .regular ⟨.polynomial 1,[51, 46, 50, 0, 10],⟨areaIndex (2,5,7),true,(66463/500000)⟩⟩,
   .regular ⟨.polynomial 9,[52, 41, 49, 42, 11],⟨areaIndex (3,5,9),true,(104849/1000000)⟩⟩, .regular ⟨.polynomial 2,[53, 36, 1, 41, 8],⟨areaIndex (2,5,8),true,(117781/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[48, 0, 39],⟨areaIndex (2,4,5),true,(303781/1000000)⟩⟩, .regular ⟨.polynomial 5,[6],⟨areaIndex (2,4,5),false,(66447/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(66447/100000)⟩, ⟨areaIndex (2,4,5),true,(303781/1000000)⟩, ⟨areaIndex (2,5,8),true,(117781/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(104849/1000000)⟩, ⟨areaIndex (2,5,7),true,(66463/500000)⟩, ⟨areaIndex (2,4,5),true,(303747/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(61453/200000)⟩, ⟨areaIndex (2,3,4),true,(33553/100000)⟩, ⟨areaIndex (3,8,9),true,(94553/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(117747/1000000)⟩, ⟨areaIndex (4,5,7),false,(16659/31250)⟩, ⟨areaIndex (3,5,7),false,(652937/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 5,[1],⟨areaIndex (2,3,4),false,(696219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[39, 48, 59, 62, 61, 8, 46],⟨areaIndex (3,4,7),true,(6017/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[40, 49, 60, 63, 61, 8, 10],⟨areaIndex (3,7,8),true,(381/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 1, 54, 58, 59, 4],⟨areaIndex (2,5,7),true,(66641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 2, 55, 59, 35, 50],⟨areaIndex (3,5,7),false,(326133/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 3, 56, 60, 5, 35],⟨areaIndex (4,5,7),false,(131957/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 45, 3, 50, 62, 2],⟨areaIndex (2,5,8),true,(117953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[1, 46, 47, 48, 52, 10, 50],⟨areaIndex (3,8,9),true,(95087/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 59, 6],⟨areaIndex (2,3,4),true,(13457/40000)⟩⟩, .regular ⟨.polynomial 7,[64, 57, 6],⟨areaIndex (2,3,8),true,(3849/12500)⟩⟩,
   .regular ⟨.polynomial 8,[60, 3, 51],⟨areaIndex (2,4,5),true,(303953/1000000)⟩⟩, .regular ⟨.polynomial 1,[67, 62, 66, 0, 10],⟨areaIndex (2,5,7),true,(26661/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(26661/200000)⟩, ⟨areaIndex (2,4,5),true,(303953/1000000)⟩, ⟨areaIndex (2,3,8),true,(3849/12500)⟩,
   ⟨areaIndex (2,3,4),true,(13457/40000)⟩, ⟨areaIndex (3,8,9),true,(95087/1000000)⟩, ⟨areaIndex (2,5,8),true,(117953/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(131957/250000)⟩, ⟨areaIndex (3,5,7),false,(326133/500000)⟩, ⟨areaIndex (2,5,7),true,(66641/500000)⟩,
   ⟨areaIndex (3,7,8),true,(381/3125)⟩, ⟨areaIndex (3,4,7),true,(6017/40000)⟩, ⟨areaIndex (2,3,4),false,(696219/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 9,[68, 57, 65, 58, 11],⟨areaIndex (3,5,9),true,(52563/500000)⟩⟩, .regular ⟨.polynomial 2,[69, 52, 1, 57, 8],⟨areaIndex (2,5,8),true,(117957/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[64, 0, 55],⟨areaIndex (2,4,5),true,(303957/1000000)⟩⟩, .regular ⟨.polynomial 5,[6],⟨areaIndex (2,4,5),false,(26543/40000)⟩⟩,
   .regular ⟨.polynomial 5,[1],⟨areaIndex (2,3,4),false,(696043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[55, 64, 75, 78, 77, 8, 62],⟨areaIndex (3,4,7),true,(30109/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[56, 65, 76, 79, 77, 8, 10],⟨areaIndex (3,7,8),true,(763/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 1, 70, 74, 75, 4],⟨areaIndex (2,5,7),true,(133339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 2, 71, 75, 51, 66],⟨areaIndex (3,5,7),false,(326101/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 3, 72, 76, 5, 51],⟨areaIndex (4,5,7),false,(527137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 61, 3, 66, 78, 2],⟨areaIndex (2,5,8),true,(117973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[1, 62, 63, 64, 68, 10, 66],⟨areaIndex (3,8,9),true,(95139/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(95139/1000000)⟩, ⟨areaIndex (2,5,8),true,(117973/1000000)⟩, ⟨areaIndex (4,5,7),false,(527137/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(326101/500000)⟩, ⟨areaIndex (2,5,7),true,(133339/1000000)⟩, ⟨areaIndex (3,7,8),true,(763/6250)⟩,
   ⟨areaIndex (3,4,7),true,(30109/200000)⟩, ⟨areaIndex (2,3,4),false,(696043/1000000)⟩, ⟨areaIndex (2,4,5),false,(26543/40000)⟩,
   ⟨areaIndex (2,4,5),true,(303957/1000000)⟩, ⟨areaIndex (2,5,8),true,(117957/1000000)⟩, ⟨areaIndex (3,5,9),true,(52563/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 6,[79, 75, 6],⟨areaIndex (2,3,4),true,(67309/200000)⟩⟩, .regular ⟨.polynomial 7,[80, 73, 6],⟨areaIndex (2,3,8),true,(3851/12500)⟩⟩,
   .regular ⟨.polynomial 8,[76, 3, 67],⟨areaIndex (2,4,5),true,(303973/1000000)⟩⟩, .regular ⟨.polynomial 9,[83, 72, 80, 73, 10],⟨areaIndex (3,5,9),true,(1643/15625)⟩⟩,
   .regular ⟨.polynomial 5,[3],⟨areaIndex (2,4,5),false,(132691/200000)⟩⟩, .regular ⟨.polynomial 5,[2],⟨areaIndex (2,3,4),false,(696027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[68, 77, 88, 91, 90, 5, 75],⟨areaIndex (3,4,7),true,(150561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[69, 78, 89, 92, 90, 5, 7],⟨areaIndex (3,7,8),true,(30527/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[2, 1, 83, 87, 3, 62],⟨areaIndex (4,5,7),false,(263523/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 72, 73, 74, 78, 5, 76],⟨areaIndex (3,8,9),true,(11893/125000)⟩⟩,
   .regular ⟨.polynomial 6,[89, 85, 3],⟨areaIndex (2,3,4),true,(336561/1000000)⟩⟩, .regular ⟨.polynomial 7,[90, 83, 3],⟨areaIndex (2,3,8),true,(77027/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(77027/250000)⟩, ⟨areaIndex (2,3,4),true,(336561/1000000)⟩, ⟨areaIndex (3,8,9),true,(11893/125000)⟩,
   ⟨areaIndex (4,5,7),false,(263523/500000)⟩, ⟨areaIndex (3,7,8),true,(30527/250000)⟩, ⟨areaIndex (3,4,7),true,(150561/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(696027/1000000)⟩, ⟨areaIndex (2,4,5),false,(132691/200000)⟩, ⟨areaIndex (3,5,9),true,(1643/15625)⟩,
   ⟨areaIndex (2,4,5),true,(303973/1000000)⟩, ⟨areaIndex (2,3,8),true,(3851/12500)⟩, ⟨areaIndex (2,3,4),true,(67309/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[74, 83, 94, 97, 96, 1, 81],⟨areaIndex (3,4,7),true,(150563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[75, 84, 95, 98, 96, 1, 3],⟨areaIndex (3,7,8),true,(122113/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[93, 89, 1],⟨areaIndex (2,3,4),true,(336563/1000000)⟩⟩, .regular ⟨.polynomial 7,[94, 87, 1],⟨areaIndex (2,3,8),true,(308113/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[84, 2, 79],⟨areaIndex (3,5,7),true,(308113/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(308113/1000000)⟩, ⟨areaIndex (2,3,8),true,(308113/1000000)⟩, ⟨areaIndex (2,3,4),true,(336563/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(122113/1000000)⟩, ⟨areaIndex (3,4,7),true,(150563/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(336563/1000000)⟩, ⟨areaIndex (2,3,8),true,(308113/1000000)⟩, ⟨areaIndex (3,5,7),true,(308113/1000000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hsub : exported.all (state6.contains) = true := by decide +kernel
  intro e he
  exact hb7 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppStage0
