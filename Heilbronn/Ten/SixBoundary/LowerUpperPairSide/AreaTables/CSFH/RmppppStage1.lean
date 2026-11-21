module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((45169/100000),(881577/1000000)), ((83193/200000),(907/1000)), ((45169/100000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((170297/1000000),(788577/1000000)), ((119863/1000000),(30209/40000)), ((21133/200000),(4649/8000)), ((10339/31250),(907/1000)), ((71/100),(1)), ((119863/1000000),(184347/250000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .affine (2,4,5,7)

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .affine (2,4,5,8)

def clause5 : Clause := [(relation5.index facts true).getD []]

def terms6 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation7 : Relation := .fan (2,4,8) 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .fan (4,5,7) 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   clause6_holds S hs,
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 9, 7],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 7, 4],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 7, 11, 8, 0],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 3,[13, 5, 0, 6, 2],⟨areaIndex (2,5,8),true,(106857/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 13, 1],⟨areaIndex (4,5,7),false,(341677/500000)⟩⟩, .regular ⟨.polynomial 5,[5, 1, 8],⟨areaIndex (2,4,8),false,(17043/25000)⟩⟩,
   .regular ⟨.polynomial 6,[20],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[8, 18, 22, 23, 20, 15, 11],⟨areaIndex (4,7,8),true,(28161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 0, 13, 17, 18, 4],⟨areaIndex (2,5,7),true,(27313/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 11, 1, 12, 19, 0],⟨areaIndex (2,5,8),true,(109317/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 19, 1],⟨areaIndex (4,5,7),false,(27173/40000)⟩⟩, .regular ⟨.polynomial 1,[11, 1, 14],⟨areaIndex (2,4,8),false,(33963/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(33963/50000)⟩, ⟨areaIndex (4,5,7),false,(27173/40000)⟩, ⟨areaIndex (2,5,8),true,(109317/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(27313/250000)⟩, ⟨areaIndex (4,7,8),true,(28161/250000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),false,(17043/25000)⟩, ⟨areaIndex (4,5,7),false,(341677/500000)⟩, ⟨areaIndex (2,5,8),true,(106857/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 7,[21, 17, 4],⟨areaIndex (2,4,8),true,(74661/250000)⟩⟩, .regular ⟨.polynomial 2,[23, 18, 22, 3, 1],⟨areaIndex (2,5,7),true,(21997/200000)⟩⟩,
   .regular ⟨.polynomial 3,[24, 16, 0, 17, 3],⟨areaIndex (2,5,8),true,(55033/500000)⟩⟩, .regular ⟨.polynomial 4,[15, 24, 1],⟨areaIndex (4,5,7),false,(10603/15625)⟩⟩,
   .regular ⟨.polynomial 5,[16, 1, 19],⟨areaIndex (2,4,8),false,(678511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[18, 28, 32, 33, 30, 4, 21],⟨areaIndex (4,7,8),true,(114719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[1, 0, 23, 27, 28, 3],⟨areaIndex (2,5,7),true,(110209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[3, 21, 1, 22, 29, 0],⟨areaIndex (2,5,8),true,(22043/200000)⟩⟩,
   .regular ⟨.polynomial 0,[20, 29, 1],⟨areaIndex (4,5,7),false,(21199/31250)⟩⟩, .regular ⟨.polynomial 1,[21, 1, 24],⟨areaIndex (2,4,8),false,(339181/500000)⟩⟩,
   .regular ⟨.polynomial 7,[31, 27, 4],⟨areaIndex (2,4,8),true,(300719/1000000)⟩⟩, .regular ⟨.polynomial 2,[33, 28, 32, 3, 1],⟨areaIndex (2,5,7),true,(110253/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(110253/1000000)⟩, ⟨areaIndex (2,4,8),true,(300719/1000000)⟩, ⟨areaIndex (2,4,8),false,(339181/500000)⟩,
   ⟨areaIndex (4,5,7),false,(21199/31250)⟩, ⟨areaIndex (2,5,8),true,(22043/200000)⟩, ⟨areaIndex (2,5,7),true,(110209/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(114719/1000000)⟩, ⟨areaIndex (2,4,8),false,(678511/1000000)⟩, ⟨areaIndex (4,5,7),false,(10603/15625)⟩,
   ⟨areaIndex (2,5,8),true,(55033/500000)⟩, ⟨areaIndex (2,5,7),true,(21997/200000)⟩, ⟨areaIndex (2,4,8),true,(74661/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 3,[34, 26, 0, 27, 3],⟨areaIndex (2,5,8),true,(55129/500000)⟩⟩, .regular ⟨.polynomial 4,[25, 34, 1],⟨areaIndex (4,5,7),false,(169581/250000)⟩⟩,
   .regular ⟨.polynomial 5,[26, 1, 29],⟨areaIndex (2,4,8),false,(678319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[28, 38, 42, 43, 40, 4, 31],⟨areaIndex (4,7,8),true,(57469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[1, 0, 33, 37, 38, 3],⟨areaIndex (2,5,7),true,(55133/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[3, 31, 1, 32, 39, 0],⟨areaIndex (2,5,8),true,(55133/500000)⟩⟩,
   .regular ⟨.polynomial 0,[30, 39, 1],⟨areaIndex (4,5,7),false,(678311/1000000)⟩⟩, .regular ⟨.polynomial 1,[31, 1, 34],⟨areaIndex (2,4,8),false,(678311/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[41, 37, 4],⟨areaIndex (2,4,8),true,(150469/500000)⟩⟩, .regular ⟨.polynomial 2,[43, 38, 42, 3, 1],⟨areaIndex (2,5,7),true,(110269/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[44, 36, 0, 37, 3],⟨areaIndex (2,5,8),true,(110269/1000000)⟩⟩, .regular ⟨.polynomial 5,[35, 0, 38],⟨areaIndex (2,4,8),false,(169577/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(169577/250000)⟩, ⟨areaIndex (2,5,8),true,(110269/1000000)⟩, ⟨areaIndex (2,5,7),true,(110269/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(150469/500000)⟩, ⟨areaIndex (2,4,8),false,(678311/1000000)⟩, ⟨areaIndex (4,5,7),false,(678311/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(55133/500000)⟩, ⟨areaIndex (2,5,7),true,(55133/500000)⟩, ⟨areaIndex (4,7,8),true,(57469/500000)⟩,
   ⟨areaIndex (2,4,8),false,(678319/1000000)⟩, ⟨areaIndex (4,5,7),false,(169581/250000)⟩, ⟨areaIndex (2,5,8),true,(55129/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[37, 47, 51, 52, 49, 3, 40],⟨areaIndex (4,7,8),true,(114961/1000000)⟩⟩, .regular ⟨.polynomial 7,[46, 42, 0],⟨areaIndex (2,4,8),true,(300961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[39, 49, 53, 54, 51, 0, 42],⟨areaIndex (4,7,8),true,(28741/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[3, 0, 44, 48, 32, 53, 51],⟨areaIndex (0,5,7),true,(75013/500000)⟩⟩,
   .regular ⟨.polynomial 7,[49, 45, 1],⟨areaIndex (2,4,8),true,(75241/250000)⟩⟩, .regular ⟨.polynomial 8,[44, 2, 43],⟨areaIndex (4,5,7),true,(75241/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(75241/250000)⟩, ⟨areaIndex (2,4,8),true,(75241/250000)⟩, ⟨areaIndex (0,5,7),true,(75013/500000)⟩,
   ⟨areaIndex (4,7,8),true,(28741/250000)⟩, ⟨areaIndex (2,4,8),true,(300961/1000000)⟩, ⟨areaIndex (4,7,8),true,(114961/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(75013/500000)⟩, ⟨areaIndex (2,4,8),true,(75241/250000)⟩, ⟨areaIndex (4,5,7),true,(75241/250000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hsub : exported.all (state3.contains) = true := by decide +kernel
  intro e he
  exact hb4 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppStage1
