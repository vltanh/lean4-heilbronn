module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rpmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((24763/200000),(108971/250000)), ((106141/1000000),(231453/500000)), ((420343/1000000),(106511/125000)), ((416173/1000000),(138523/200000)), ((387411/1000000),(335191/500000)), ((687931/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((323743/500000),(106511/125000)), ((404443/1000000),(35273/62500)), ((175129/1000000),(458099/1000000)), ((32821/50000),(430637/500000)), ((71/100),(1)), ((123827/1000000),(25887/100000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false,
   Bracket.fact (4,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(25063216629/125000000000)⟩, ⟨areaIndex (3,5,9),false,(13158593/20000000)⟩, ⟨areaIndex (3,4,9),false,(109393730533/250000000000)⟩,
   ⟨areaIndex (3,4,5),false,(123562667889/250000000000)⟩, ⟨areaIndex (2,3,4),false,(30123309859/50000000000)⟩, ⟨areaIndex (0,7,9),false,(55068153771/125000000000)⟩,
   ⟨areaIndex (0,4,5),false,(58737865267/100000000000)⟩, ⟨areaIndex (0,3,9),false,(142197/250000)⟩, ⟨areaIndex (0,3,4),false,(381461147431/500000000000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(28712191443/100000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(28523079331/62500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(81598451921/500000000000)⟩,
   ⟨areaIndex (0,4,9),true,(234549765377/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(16998669979/62500000000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (25063216629/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (13158593/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (109393730533/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (123562667889/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (30123309859/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,7,9) false false
      [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12])] (55068153771/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (58737865267/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (142197/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (381461147431/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (28712191443/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (28523079331/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (81598451921/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (234549765377/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (16998669979/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨4,0,3,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 3 5 2 4 7 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 4 9 0 3 5 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .affine (0,3,5,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,3,7,9)

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (0,4,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (3,4,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def terms11 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation12 : Relation := .fan (0,4,5) 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .fan (3,4,5) 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   clause11_holds S hs,
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[28, 26, 16],⟨areaIndex (0,3,4),true,(228989/500000)⟩⟩, .regular ⟨.polynomial 1,[29, 24, 15],⟨areaIndex (0,3,5),true,(87299/250000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 13, 27, 19, 8],⟨areaIndex (3,4,8),true,(58343/500000)⟩⟩, .regular ⟨.polynomial 3,[1, 14, 30, 16, 6],⟨areaIndex (0,5,8),true,(118203/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 19, 28, 23, 11],⟨areaIndex (2,4,9),true,(61159/500000)⟩⟩, .regular ⟨.polynomial 5,[14, 26, 23, 22, 0, 19, 6],⟨areaIndex (2,4,7),true,(30309/250000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 15, 20, 30, 34, 16, 8],⟨areaIndex (0,5,7),true,(234939/1000000)⟩⟩, .regular ⟨.polynomial 7,[35, 0, 21],⟨areaIndex (0,3,5),true,(420939/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 13, 8],⟨areaIndex (0,3,9),false,(548051/1000000)⟩⟩, .regular ⟨.polynomial 9,[34, 5, 20],⟨areaIndex (0,4,5),true,(304203/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 23, 21],⟨areaIndex (3,4,5),true,(151343/500000)⟩⟩, .regular ⟨.polynomial 11,[1],⟨areaIndex (0,2,5),true,(304203/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(304203/1000000)⟩, ⟨areaIndex (3,4,5),true,(151343/500000)⟩, ⟨areaIndex (0,4,5),true,(304203/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(548051/1000000)⟩, ⟨areaIndex (0,3,5),true,(420939/1000000)⟩, ⟨areaIndex (0,5,7),true,(234939/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(30309/250000)⟩, ⟨areaIndex (2,4,9),true,(61159/500000)⟩, ⟨areaIndex (0,5,8),true,(118203/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(58343/500000)⟩, ⟨areaIndex (0,3,5),true,(87299/250000)⟩, ⟨areaIndex (0,3,4),true,(228989/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[20, 28, 38, 40, 41, 31, 7],⟨areaIndex (2,7,9),true,(96573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[19, 24, 9, 38, 12, 2],⟨areaIndex (3,4,8),true,(30109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[18, 30, 8, 34, 2, 6, 4],⟨areaIndex (0,5,7),true,(163847/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[18, 26, 28, 1, 7, 5],⟨areaIndex (0,5,8),true,(27289/200000)⟩⟩,
   .regular ⟨.polynomial 1,[44, 1, 30],⟨areaIndex (0,3,5),true,(256847/500000)⟩⟩, .regular ⟨.polynomial 12,[42, 1, 28],⟨areaIndex (0,4,5),true,(64489/200000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 31, 29],⟨areaIndex (3,4,5),true,(76609/250000)⟩⟩, .regular ⟨.polynomial 2,[18, 30, 44, 0, 25],⟨areaIndex (3,4,8),true,(12103/100000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 31, 2, 33, 23],⟨areaIndex (0,5,8),true,(15733/100000)⟩⟩, .regular ⟨.polynomial 4,[50, 36, 45, 40, 12],⟨areaIndex (2,4,9),true,(63473/500000)⟩⟩,
   .regular ⟨.polynomial 5,[31, 43, 9, 3, 0, 36, 23],⟨areaIndex (2,4,7),true,(15929/125000)⟩⟩, .regular ⟨.polynomial 9,[48, 2, 34],⟨areaIndex (0,4,5),true,(34333/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(34333/100000)⟩, ⟨areaIndex (2,4,7),true,(15929/125000)⟩, ⟨areaIndex (2,4,9),true,(63473/500000)⟩,
   ⟨areaIndex (0,5,8),true,(15733/100000)⟩, ⟨areaIndex (3,4,8),true,(12103/100000)⟩, ⟨areaIndex (3,4,5),true,(76609/250000)⟩,
   ⟨areaIndex (0,4,5),true,(64489/200000)⟩, ⟨areaIndex (0,3,5),true,(256847/500000)⟩, ⟨areaIndex (0,5,8),true,(27289/200000)⟩,
   ⟨areaIndex (0,5,7),true,(163847/500000)⟩, ⟨areaIndex (3,4,8),true,(30109/250000)⟩, ⟨areaIndex (2,7,9),true,(96573/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 10,[4, 37, 35],⟨areaIndex (3,4,5),true,(30703/100000)⟩⟩, .regular ⟨.polynomial 11,[1],⟨areaIndex (0,2,5),true,(34333/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[34, 42, 52, 54, 55, 45, 4],⟨areaIndex (2,7,9),true,(48569/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[33, 38, 6, 52, 26, 2],⟨areaIndex (3,4,8),true,(30281/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[32, 44, 5, 48, 2, 11, 4],⟨areaIndex (0,5,7),true,(94841/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[32, 40, 42, 1, 12, 5],⟨areaIndex (0,5,8),true,(8063/50000)⟩⟩,
   .regular ⟨.polynomial 1,[58, 1, 44],⟨areaIndex (0,3,5),true,(141341/250000)⟩⟩, .regular ⟨.polynomial 12,[56, 1, 42],⟨areaIndex (0,4,5),true,(17363/50000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 45, 43],⟨areaIndex (3,4,5),true,(76781/250000)⟩⟩, .regular ⟨.polynomial 2,[32, 44, 58, 0, 39],⟨areaIndex (3,4,8),true,(121139/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 45, 2, 47, 37],⟨areaIndex (0,5,8),true,(85861/500000)⟩⟩, .regular ⟨.polynomial 5,[44, 56, 8, 2, 13, 49, 36],⟨areaIndex (2,4,7),true,(127797/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(127797/1000000)⟩, ⟨areaIndex (0,5,8),true,(85861/500000)⟩, ⟨areaIndex (3,4,8),true,(121139/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(76781/250000)⟩, ⟨areaIndex (0,4,5),true,(17363/50000)⟩, ⟨areaIndex (0,3,5),true,(141341/250000)⟩,
   ⟨areaIndex (0,5,8),true,(8063/50000)⟩, ⟨areaIndex (0,5,7),true,(94841/250000)⟩, ⟨areaIndex (3,4,8),true,(30281/250000)⟩,
   ⟨areaIndex (2,7,9),true,(48569/500000)⟩, ⟨areaIndex (0,2,5),true,(34333/100000)⟩, ⟨areaIndex (3,4,5),true,(30703/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 9,[61, 1, 47],⟨areaIndex (0,4,5),true,(178861/500000)⟩⟩, .regular ⟨.polynomial 10,[3, 50, 48],⟨areaIndex (3,4,5),true,(307139/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[1],⟨areaIndex (0,2,5),true,(178861/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[45, 50, 4, 64, 38, 1],⟨areaIndex (3,4,8),true,(121141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[44, 56, 4, 60, 1, 9, 3],⟨areaIndex (0,5,7),true,(401767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[44, 52, 54, 1, 10, 4],⟨areaIndex (0,5,8),true,(173691/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[70, 1, 56],⟨areaIndex (0,3,5),true,(587767/1000000)⟩⟩, .regular ⟨.polynomial 12,[68, 1, 54],⟨areaIndex (0,4,5),true,(359691/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 57, 55],⟨areaIndex (3,4,5),true,(307141/1000000)⟩⟩, .regular ⟨.polynomial 3,[2, 56, 1, 58, 48],⟨areaIndex (0,5,8),true,(178277/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[55, 67, 19, 1, 24, 60, 47],⟨areaIndex (2,4,7),true,(127799/1000000)⟩⟩, .regular ⟨.polynomial 9,[72, 1, 58],⟨areaIndex (0,4,5),true,(364277/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(364277/1000000)⟩, ⟨areaIndex (2,4,7),true,(127799/1000000)⟩, ⟨areaIndex (0,5,8),true,(178277/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(307141/1000000)⟩, ⟨areaIndex (0,4,5),true,(359691/1000000)⟩, ⟨areaIndex (0,3,5),true,(587767/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(173691/1000000)⟩, ⟨areaIndex (0,5,7),true,(401767/1000000)⟩, ⟨areaIndex (3,4,8),true,(121141/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(178861/500000)⟩, ⟨areaIndex (3,4,5),true,(307139/1000000)⟩, ⟨areaIndex (0,4,5),true,(178861/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 11,[0],⟨areaIndex (0,2,5),true,(364277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[53, 65, 2, 69, 0, 6, 1],⟨areaIndex (0,5,7),true,(82337/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[53, 61, 63, 10, 7, 2],⟨areaIndex (0,5,8),true,(8957/50000)⟩⟩, .regular ⟨.polynomial 1,[79, 1, 65],⟨areaIndex (0,3,5),true,(119537/200000)⟩⟩,
   .regular ⟨.polynomial 12,[77, 1, 63],⟨areaIndex (0,4,5),true,(18257/50000)⟩⟩, .regular ⟨.polynomial 3,[1, 64, 0, 66, 56],⟨areaIndex (0,5,8),true,(11323/62500)⟩⟩,
   .regular ⟨.polynomial 9,[79, 0, 65],⟨areaIndex (0,4,5),true,(5737/15625)⟩⟩, .regular ⟨.polynomial 11,[0],⟨areaIndex (0,2,5),true,(5737/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[60, 72, 9, 76, 0, 4, 1],⟨areaIndex (0,5,7),true,(208033/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[60, 68, 70, 17, 5, 2],⟨areaIndex (0,5,8),true,(3631/20000)⟩⟩,
   .regular ⟨.polynomial 1,[86, 1, 72],⟨areaIndex (0,3,5),true,(301033/500000)⟩⟩, .regular ⟨.polynomial 12,[84, 1, 70],⟨areaIndex (0,4,5),true,(7351/20000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(7351/20000)⟩, ⟨areaIndex (0,3,5),true,(301033/500000)⟩, ⟨areaIndex (0,5,8),true,(3631/20000)⟩,
   ⟨areaIndex (0,5,7),true,(208033/500000)⟩, ⟨areaIndex (0,2,5),true,(5737/15625)⟩, ⟨areaIndex (0,4,5),true,(5737/15625)⟩,
   ⟨areaIndex (0,5,8),true,(11323/62500)⟩, ⟨areaIndex (0,4,5),true,(18257/50000)⟩, ⟨areaIndex (0,3,5),true,(119537/200000)⟩,
   ⟨areaIndex (0,5,8),true,(8957/50000)⟩, ⟨areaIndex (0,5,7),true,(82337/200000)⟩, ⟨areaIndex (0,2,5),true,(364277/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 3,[1, 71, 0, 73, 63],⟨areaIndex (0,5,8),true,(91223/500000)⟩⟩, .regular ⟨.polynomial 9,[86, 0, 72],⟨areaIndex (0,4,5),true,(184223/500000)⟩⟩,
   .regular ⟨.polynomial 11,[0],⟨areaIndex (0,2,5),true,(184223/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[67, 79, 16, 83, 0, 4, 1],⟨areaIndex (0,5,7),true,(209001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[67, 75, 77, 24, 5, 2],⟨areaIndex (0,5,8),true,(36523/200000)⟩⟩, .regular ⟨.polynomial 1,[93, 1, 79],⟨areaIndex (0,3,5),true,(302001/500000)⟩⟩,
   .regular ⟨.polynomial 12,[91, 1, 77],⟨areaIndex (0,4,5),true,(73723/200000)⟩⟩, .regular ⟨.polynomial 3,[1, 78, 0, 80, 70],⟨areaIndex (0,5,8),true,(183011/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[93, 0, 79],⟨areaIndex (0,4,5),true,(369011/1000000)⟩⟩, .regular ⟨.polynomial 11,[0],⟨areaIndex (0,2,5),true,(369011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[74, 86, 23, 90, 0, 4, 1],⟨areaIndex (0,5,7),true,(209429/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[74, 82, 84, 31, 5, 2],⟨areaIndex (0,5,8),true,(36617/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(36617/200000)⟩, ⟨areaIndex (0,5,7),true,(209429/500000)⟩, ⟨areaIndex (0,2,5),true,(369011/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(369011/1000000)⟩, ⟨areaIndex (0,5,8),true,(183011/1000000)⟩, ⟨areaIndex (0,4,5),true,(73723/200000)⟩,
   ⟨areaIndex (0,3,5),true,(302001/500000)⟩, ⟨areaIndex (0,5,8),true,(36523/200000)⟩, ⟨areaIndex (0,5,7),true,(209001/500000)⟩,
   ⟨areaIndex (0,2,5),true,(184223/500000)⟩, ⟨areaIndex (0,4,5),true,(184223/500000)⟩, ⟨areaIndex (0,5,8),true,(91223/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 1,[100, 1, 86],⟨areaIndex (0,3,5),true,(302429/500000)⟩⟩, .regular ⟨.polynomial 12,[98, 1, 84],⟨areaIndex (0,4,5),true,(73817/200000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 85, 0, 87, 77],⟨areaIndex (0,5,8),true,(9163/50000)⟩⟩, .regular ⟨.polynomial 9,[100, 0, 86],⟨areaIndex (0,4,5),true,(18463/50000)⟩⟩,
   .regular ⟨.polynomial 11,[0],⟨areaIndex (0,2,5),true,(18463/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[81, 93, 30, 97, 0, 4, 1],⟨areaIndex (0,5,7),true,(104809/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[81, 89, 91, 38, 5, 2],⟨areaIndex (0,5,8),true,(183293/1000000)⟩⟩, .regular ⟨.polynomial 1,[107, 1, 93],⟨areaIndex (0,3,5),true,(151309/250000)⟩⟩,
   .regular ⟨.polynomial 12,[105, 1, 91],⟨areaIndex (0,4,5),true,(369293/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 92, 0, 94, 84],⟨areaIndex (0,5,8),true,(18337/100000)⟩⟩,
   .regular ⟨.polynomial 9,[107, 0, 93],⟨areaIndex (0,4,5),true,(36937/100000)⟩⟩, .regular ⟨.polynomial 11,[0],⟨areaIndex (0,2,5),true,(36937/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(36937/100000)⟩, ⟨areaIndex (0,4,5),true,(36937/100000)⟩, ⟨areaIndex (0,5,8),true,(18337/100000)⟩,
   ⟨areaIndex (0,4,5),true,(369293/1000000)⟩, ⟨areaIndex (0,3,5),true,(151309/250000)⟩, ⟨areaIndex (0,5,8),true,(183293/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(104809/250000)⟩, ⟨areaIndex (0,2,5),true,(18463/50000)⟩, ⟨areaIndex (0,4,5),true,(18463/50000)⟩,
   ⟨areaIndex (0,5,8),true,(9163/50000)⟩, ⟨areaIndex (0,4,5),true,(73817/200000)⟩, ⟨areaIndex (0,3,5),true,(302429/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[88, 100, 37, 104, 0, 4, 1],⟨areaIndex (0,5,7),true,(419403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[88, 96, 98, 45, 5, 2],⟨areaIndex (0,5,8),true,(36677/200000)⟩⟩,
   .regular ⟨.polynomial 1,[114, 1, 100],⟨areaIndex (0,3,5),true,(605403/1000000)⟩⟩, .regular ⟨.polynomial 12,[112, 1, 98],⟨areaIndex (0,4,5),true,(73877/200000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 99, 0, 101, 91],⟨areaIndex (0,5,8),true,(183419/1000000)⟩⟩, .regular ⟨.polynomial 9,[114, 0, 100],⟨areaIndex (0,4,5),true,(369419/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(369419/1000000)⟩, ⟨areaIndex (0,5,8),true,(183419/1000000)⟩, ⟨areaIndex (0,4,5),true,(73877/200000)⟩,
   ⟨areaIndex (0,3,5),true,(605403/1000000)⟩, ⟨areaIndex (0,5,8),true,(36677/200000)⟩, ⟨areaIndex (0,5,7),true,(419403/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(369419/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hb6 := replay_sound hs hx hr hb5 steps5_checked
  have hb7 := replay_sound hs hx hr hb6 steps6_checked
  have hb8 := replay_sound hs hx hr hb7 steps7_checked
  have hsub : exported.all (state7.contains) = true := by decide +kernel
  intro e he
  exact hb8 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmpmmmStage1
