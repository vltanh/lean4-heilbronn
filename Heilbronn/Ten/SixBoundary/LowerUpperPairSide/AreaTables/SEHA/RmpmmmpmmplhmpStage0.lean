module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLHmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmplhmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((95517/250000),(117543/200000)), ((150501/1000000),(43931/125000)), ((679773/1000000),(11009/12500)), ((638027/1000000),(907/1000)), ((2503/15625),(78551/200000)), ((83511/100000),(1)), ((111727/500000),(129943/250000)), ((31839/250000),(333007/1000000)), ((373161/500000),(34559/40000)), ((332527/1000000),(163073/250000)), ((49743/200000),(62283/125000)), ((67341/125000),(95833/125000)), ((41767/50000),(1)), ((31839/250000),(222423/500000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,2,6) false, Bracket.fact (1,4,6) true,
   Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,3,6) false, Bracket.fact (0,6,7) true, Bracket.fact (0,6,8) true,
   Bracket.fact (0,6,9) true, Bracket.fact (1,5,6) false, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (4,6,9) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true,
   Bracket.fact (6,7,8) true, Bracket.fact (6,7,9) false, Bracket.fact (6,8,9) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (1,6,8) false, Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (1,6,9),false,(10943924449/40000000000)⟩, ⟨areaIndex (1,6,7),false,(254164540937/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(78551/200000)⟩,
   ⟨areaIndex (1,3,6),false,(41507864233/125000000000)⟩, ⟨areaIndex (1,2,5),false,(730219/1000000)⟩, ⟨areaIndex (0,1,9),false,(566213072631/1000000000000)⟩,
   ⟨areaIndex (0,1,7),false,(530466524621/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(75144948701/200000000000)⟩, ⟨areaIndex (0,1,3),false,(17498176867/25000000000)⟩,
   ⟨areaIndex (0,1,2),false,(85832131917/200000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(95730696727/125000000000)⟩, ⟨areaIndex (1,3,4),true,(611086551/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(4367077091/40000000000)⟩, ⟨areaIndex (0,4,6),true,(66464458163/500000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(74881490517/200000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (1,6,9) false false
      [((-1),[6, 13]), ((1),[1, 13]), ((1),[7, 12]), ((-1),[1, 7])] (10943924449/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,6,7) false false
      [((-1),[6, 9]), ((1),[1, 9]), ((1),[7, 8]), ((-1),[1, 7])] (254164540937/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,6) true false
      [((1),[7]), ((-1),[1, 7]), ((-1),[3, 6]), ((1),[1, 3])] (41507864233/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (730219/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (566213072631/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (530466524621/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (75144948701/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (17498176867/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (85832131917/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (95730696727/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (611086551/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (4367077091/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,6) false true
      [((1),[4, 7]), ((-1),[0, 4]), ((-1),[6]), ((1),[0, 6])] (66464458163/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (74881490517/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,2) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,4) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,3) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,6⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,4,6⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,2,3,4,6⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨1,2,4,5,6⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨1,2,4,6,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨1,2,4,6,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨1,3,4,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨1,3,4,6,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15]

theorem clauses_hold (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 25, 23],⟨areaIndex (1,2,6),false,(243161/1000000)⟩⟩, .regular ⟨.polynomial 1,[26, 23, 16],⟨areaIndex (0,1,4),true,(19933/62500)⟩⟩,
   .regular ⟨.polynomial 1,[9, 27, 17],⟨areaIndex (0,4,6),false,(7589/40000)⟩⟩, .regular ⟨.polynomial 2,[24, 20, 13],⟨areaIndex (1,2,3),true,(36897/125000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 27, 29, 28, 1],⟨areaIndex (0,1,2),true,(339861/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 24, 3, 1, 13],⟨areaIndex (1,2,4),true,(215611/500000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 21, 31, 0, 13],⟨areaIndex (1,2,6),true,(190859/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 20, 33, 28, 11],⟨areaIndex (0,1,7),true,(84227/250000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 21, 34, 29, 14],⟨areaIndex (1,2,5),true,(231887/500000)⟩⟩, .regular ⟨.polynomial 7,[4, 20, 1, 29, 14],⟨areaIndex (1,2,7),true,(55579/500000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 25, 3, 29, 13],⟨areaIndex (1,2,4),true,(433901/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 25, 2, 26, 13],⟨areaIndex (1,2,6),true,(212559/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(212559/1000000)⟩, ⟨areaIndex (1,2,4),true,(433901/1000000)⟩, ⟨areaIndex (1,2,7),true,(55579/500000)⟩,
   ⟨areaIndex (1,2,5),true,(231887/500000)⟩, ⟨areaIndex (0,1,7),true,(84227/250000)⟩, ⟨areaIndex (1,2,6),true,(190859/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(215611/500000)⟩, ⟨areaIndex (0,1,2),true,(339861/1000000)⟩, ⟨areaIndex (1,2,3),true,(36897/125000)⟩,
   ⟨areaIndex (0,4,6),false,(7589/40000)⟩, ⟨areaIndex (0,1,4),true,(19933/62500)⟩, ⟨areaIndex (1,2,6),false,(243161/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 9,[11, 14, 3, 27, 26],⟨areaIndex (1,2,4),false,(563137/1000000)⟩⟩, .regular ⟨.polynomial 10,[0, 14, 3, 28, 1],⟨areaIndex (1,4,7),false,(624729/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[1, 14, 34, 29, 2],⟨areaIndex (1,4,9),false,(2138/3125)⟩⟩, .regular ⟨.polynomial 12,[34, 29, 33, 30, 17],⟨areaIndex (1,3,6),true,(163021/500000)⟩⟩,
   .regular ⟨.polynomial 12,[35, 30, 34, 31, 19],⟨areaIndex (1,4,5),true,(385633/1000000)⟩⟩, .regular ⟨.polynomial 12,[20, 19, 36, 31, 32],⟨areaIndex (1,3,5),false,(791273/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[21, 20, 37, 32, 36],⟨areaIndex (1,4,6),false,(12011/125000)⟩⟩, .regular ⟨.polynomial 13,[38, 32, 36, 2, 1],⟨areaIndex (1,4,7),true,(72661/125000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 6, 39, 33, 3],⟨areaIndex (1,3,7),false,(36427/200000)⟩⟩, .regular ⟨.polynomial 14,[3, 6, 37, 4, 33],⟨areaIndex (1,3,4),false,(625023/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[0, 23, 1, 3, 2],⟨areaIndex (1,3,6),false,(60679/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,6),false,(60679/200000)⟩, ⟨areaIndex (1,3,4),false,(625023/1000000)⟩, ⟨areaIndex (1,3,7),false,(36427/200000)⟩,
   ⟨areaIndex (1,4,7),true,(72661/125000)⟩, ⟨areaIndex (1,4,6),false,(12011/125000)⟩, ⟨areaIndex (1,3,5),false,(791273/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(385633/1000000)⟩, ⟨areaIndex (1,3,6),true,(163021/500000)⟩, ⟨areaIndex (1,4,9),false,(2138/3125)⟩,
   ⟨areaIndex (1,4,7),false,(624729/1000000)⟩, ⟨areaIndex (1,2,4),false,(563137/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  exact false_of_endpoints (l := 7) (u := 0)
    (index := areaIndex (1,3,6)) (low := (163021/500000))
    (high := (60679/200000)) hb2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmplhmpStage0
