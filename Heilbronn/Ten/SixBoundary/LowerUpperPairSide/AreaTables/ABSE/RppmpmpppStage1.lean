module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppmpmppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmpppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((290069/500000),(130499/200000)), ((111067/500000),(66131/200000)), ((222161/500000),(64359/125000)), ((791263/1000000),(17751/20000)), ((222161/500000),(64359/125000)), ((927643/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((147043/500000),(348731/1000000)), ((26551/62500),(248229/500000)), ((591141/1000000),(35903/50000)), ((250273/500000),(287433/500000)), ((951293/1000000),(1)), ((341859/1000000),(219073/500000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(192605458287/500000000000)⟩, ⟨areaIndex (2,5,9),false,(187588976753/250000000000)⟩, ⟨areaIndex (1,3,7),false,(9118962399/25000000000)⟩,
   ⟨areaIndex (1,3,5),false,(9750210317/10000000000)⟩, ⟨areaIndex (0,5,9),false,(209931/500000)⟩, ⟨areaIndex (0,3,9),false,(545691/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(278627511811/500000000000)⟩, ⟨areaIndex (0,2,3),false,(19337955949/25000000000)⟩, ⟨areaIndex (0,1,8),false,(225643259707/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(29208684441/40000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(328467524079/1000000000000)⟩, ⟨areaIndex (2,3,9),true,(26553379407/200000000000)⟩,
   ⟨areaIndex (2,3,5),true,(5358904729/6250000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(40662815967/250000000000)⟩,
   ⟨areaIndex (0,3,8),true,(1040613149/8000000000)⟩, ⟨areaIndex (0,3,5),true,(68787/250000)⟩, ⟨areaIndex (0,2,8),true,(150981832617/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(4664257793/40000000000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (192605458287/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (187588976753/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,7) true false
      [((1),[9]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[1, 3])] (9118962399/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (9750210317/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (209931/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (545691/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (278627511811/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (19337955949/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (225643259707/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (29208684441/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (328467524079/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false true
      [((1),[13]), ((-1),[2, 13]), ((-1),[3, 12]), ((1),[2, 3])] (26553379407/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (5358904729/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (40662815967/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) false true
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (1040613149/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (68787/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (150981832617/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (4664257793/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,5,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,7,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,3,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,3,5,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,2,5,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 10],⟨areaIndex (2,7,8),false,(75253/500000)⟩⟩, .regular ⟨.polynomial 1,[21, 19, 12],⟨areaIndex (0,5,9),true,(348651/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 20, 13],⟨areaIndex (0,5,8),false,(116931/500000)⟩⟩, .regular ⟨.polynomial 2,[3, 15, 13],⟨areaIndex (3,8,9),false,(199211/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[30, 23, 29, 25, 12],⟨areaIndex (0,3,7),true,(176627/1000000)⟩⟩, .regular ⟨.polynomial 4,[10, 2, 27, 23, 3],⟨areaIndex (0,3,8),false,(73159/250000)⟩⟩,
   .regular ⟨.polynomial 5,[33, 20, 30, 23, 12],⟨areaIndex (1,2,3),true,(68989/500000)⟩⟩, .regular ⟨.polynomial 6,[31, 23, 28, 0, 16],⟨areaIndex (2,3,8),true,(56483/500000)⟩⟩,
   .regular ⟨.polynomial 7,[34, 20, 3, 24, 10],⟨areaIndex (0,3,8),true,(221977/1000000)⟩⟩, .regular ⟨.polynomial 8,[31, 1, 0, 24, 16],⟨areaIndex (3,5,8),true,(143119/500000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 0, 26, 25, 13],⟨areaIndex (2,3,8),true,(122289/1000000)⟩⟩, .regular ⟨.polynomial 10,[34, 23, 30, 0, 10],⟨areaIndex (0,3,8),true,(32769/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(32769/125000)⟩, ⟨areaIndex (2,3,8),true,(122289/1000000)⟩, ⟨areaIndex (3,5,8),true,(143119/500000)⟩,
   ⟨areaIndex (0,3,8),true,(221977/1000000)⟩, ⟨areaIndex (2,3,8),true,(56483/500000)⟩, ⟨areaIndex (1,2,3),true,(68989/500000)⟩,
   ⟨areaIndex (0,3,8),false,(73159/250000)⟩, ⟨areaIndex (0,3,7),true,(176627/1000000)⟩, ⟨areaIndex (3,8,9),false,(199211/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(116931/500000)⟩, ⟨areaIndex (0,5,9),true,(348651/1000000)⟩, ⟨areaIndex (2,7,8),false,(75253/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[6, 11, 31, 1, 24],⟨areaIndex (0,2,8),false,(351297/1000000)⟩⟩, .regular ⟨.polynomial 11,[0, 9, 31, 2, 1],⟨areaIndex (2,8,9),false,(223571/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[37, 25, 32, 27, 0],⟨areaIndex (0,5,8),true,(262243/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(262243/1000000)⟩, ⟨areaIndex (2,8,9),false,(223571/1000000)⟩, ⟨areaIndex (0,2,8),false,(351297/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  exact false_of_endpoints (l := 0) (u := 12)
    (index := areaIndex (0,5,8)) (low := (262243/1000000))
    (high := (116931/500000)) hb2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmpppStage1
