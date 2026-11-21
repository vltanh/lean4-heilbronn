module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((130961/250000),(790583/1000000)), ((97657/500000),(221409/500000)), ((631933/1000000),(879387/1000000)), ((829623/1000000),(907/1000)), ((311501/1000000),(184823/250000)), ((829623/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((225887/1000000),(518761/1000000)), ((384029/1000000),(668149/1000000)), ((244437/500000),(165097/200000)), ((229773/500000),(46043/62500)), ((394817/500000),(1)), ((6797/50000),(213/1000))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (1,3,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (4,7,9) true, Bracket.fact (1,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(502668729/1000000000)⟩, ⟨areaIndex (2,5,8),false,(41193091119/62500000000)⟩, ⟨areaIndex (2,3,5),false,(941230231/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(82337353/125000000)⟩, ⟨areaIndex (1,4,5),false,(184823/250000)⟩, ⟨areaIndex (1,3,9),false,(15511529679/25000000000)⟩,
   ⟨areaIndex (1,3,7),false,(284518506559/500000000000)⟩, ⟨areaIndex (1,3,5),false,(490917899/500000000)⟩, ⟨areaIndex (0,8,9),false,(1665790417/3125000000)⟩,
   ⟨areaIndex (0,3,9),false,(38553/50000)⟩, ⟨areaIndex (0,2,8),false,(77449701371/125000000000)⟩, ⟨areaIndex (0,2,3),false,(892958596379/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(338602652171/500000000000)⟩, ⟨areaIndex (0,1,3),false,(421067271553/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(829623/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(291705407501/1000000000000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(829623/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(31378830729/200000000000)⟩,
   ⟨areaIndex (1,2,4),true,(37823/200000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(30837710809/250000000000)⟩,
   ⟨areaIndex (0,2,3),true,(717075840807/1000000000000)⟩, ⟨areaIndex (0,1,9),true,(30234269953/125000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(4953337903/50000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (502668729/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (41193091119/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (941230231/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (82337353/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (184823/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (15511529679/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,7) true false
      [((1),[9]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[1, 3])] (284518506559/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (490917899/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (1665790417/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (38553/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (77449701371/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (892958596379/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (338602652171/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (421067271553/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (829623/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (291705407501/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (829623/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (31378830729/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (37823/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (30837710809/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (717075840807/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (30234269953/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (4953337903/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 3 1 2 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 8 2 3 5 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 2 0 3 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 0 2 5 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 5 0 1 3 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 0 3 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 4 5 0 1 3 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 7 0 1 2 3

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 0 1 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,1,3,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,1,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,2,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,3,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,4,5,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,3,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,5,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,1,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,9) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,3,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,4,5) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,3,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,5) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨8,0,3,7,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 0 7 2 3 4 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 3 5 1 2 4 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,7,8,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (0,2,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 43, 35],⟨areaIndex (3,7,9),false,(29253/50000)⟩⟩, .regular ⟨.polynomial 1,[49, 41, 48, 45, 13],⟨areaIndex (0,3,5),true,(56123/500000)⟩⟩,
   .regular ⟨.polynomial 2,[44, 37, 43, 38, 10],⟨areaIndex (0,3,7),true,(27461/200000)⟩⟩, .regular ⟨.polynomial 3,[35, 24, 33, 26, 3],⟨areaIndex (1,2,3),true,(91259/500000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 31, 46, 0, 17],⟨areaIndex (2,3,8),true,(19869/200000)⟩⟩, .regular ⟨.polynomial 5,[53, 26, 46, 1, 16],⟨areaIndex (1,3,9),true,(21413/100000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 34, 3, 35, 19],⟨areaIndex (3,5,7),true,(43113/250000)⟩⟩, .regular ⟨.polynomial 7,[55, 22, 4, 34, 13],⟨areaIndex (0,3,8),true,(135863/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 2, 49, 35, 21],⟨areaIndex (3,8,9),true,(55593/500000)⟩⟩, .regular ⟨.polynomial 9,[7, 4, 1, 32, 20],⟨areaIndex (3,5,8),true,(69357/500000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 1, 51, 25, 9],⟨areaIndex (0,3,8),true,(13641/100000)⟩⟩, .regular ⟨.polynomial 11,[7, 1, 38, 34, 18],⟨areaIndex (2,3,8),true,(6523/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(6523/62500)⟩, ⟨areaIndex (0,3,8),true,(13641/100000)⟩, ⟨areaIndex (3,5,8),true,(69357/500000)⟩,
   ⟨areaIndex (3,8,9),true,(55593/500000)⟩, ⟨areaIndex (0,3,8),true,(135863/1000000)⟩, ⟨areaIndex (3,5,7),true,(43113/250000)⟩,
   ⟨areaIndex (1,3,9),true,(21413/100000)⟩, ⟨areaIndex (2,3,8),true,(19869/200000)⟩, ⟨areaIndex (1,2,3),true,(91259/500000)⟩,
   ⟨areaIndex (0,3,7),true,(27461/200000)⟩, ⟨areaIndex (0,3,5),true,(56123/500000)⟩, ⟨areaIndex (3,7,9),false,(29253/50000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41, 27, 39, 5, 18],⟨areaIndex (3,5,8),true,(163773/1000000)⟩⟩, .regular ⟨.polynomial 13,[60, 36, 11, 45, 20],⟨areaIndex (0,2,5),true,(48259/500000)⟩⟩,
   .regular ⟨.polynomial 14,[61, 31, 54, 43, 18],⟨areaIndex (0,3,5),true,(58031/500000)⟩⟩, .regular ⟨.polynomial 15,[61, 36, 56, 45, 20],⟨areaIndex (0,2,9),true,(35069/250000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 13, 41, 61, 47, 60, 29],⟨areaIndex (2,4,7),true,(24729/200000)⟩⟩, .regular ⟨.polynomial 17,[40, 53, 36, 6, 39, 54, 27],⟨areaIndex (3,5,7),true,(46719/250000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 48, 9, 67, 52, 14, 27],⟨areaIndex (1,2,8),true,(4839/50000)⟩⟩, .regular ⟨.polynomial 19,[5, 47, 38, 67, 57, 15, 26],⟨areaIndex (0,2,7),true,(2209/20000)⟩⟩,
   .regular ⟨.polynomial 20,[68, 39, 48, 6, 17, 52, 22],⟨areaIndex (0,1,7),true,(120069/1000000)⟩⟩, .regular ⟨.polynomial 21,[36, 7, 57, 44, 10, 40, 22],⟨areaIndex (0,3,7),true,(149929/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[50, 62, 0, 48, 1, 39, 35],⟨areaIndex (4,5,7),true,(24001/250000)⟩⟩, .regular ⟨.polynomial 23,[72, 5, 19, 61, 71, 42, 34],⟨areaIndex (1,5,7),true,(5601/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(5601/50000)⟩, ⟨areaIndex (4,5,7),true,(24001/250000)⟩, ⟨areaIndex (0,3,7),true,(149929/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(120069/1000000)⟩, ⟨areaIndex (0,2,7),true,(2209/20000)⟩, ⟨areaIndex (1,2,8),true,(4839/50000)⟩,
   ⟨areaIndex (3,5,7),true,(46719/250000)⟩, ⟨areaIndex (2,4,7),true,(24729/200000)⟩, ⟨areaIndex (0,2,9),true,(35069/250000)⟩,
   ⟨areaIndex (0,3,5),true,(58031/500000)⟩, ⟨areaIndex (0,2,5),true,(48259/500000)⟩, ⟨areaIndex (3,5,8),true,(163773/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[53, 60, 9, 48, 71, 39, 37],⟨areaIndex (5,7,8),true,(22941/200000)⟩⟩, .regular ⟨.polynomial 25,[38, 14, 52],⟨areaIndex (0,1,8),false,(24509/40000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 62, 50],⟨areaIndex (0,1,8),true,(306069/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 63, 45],⟨areaIndex (0,2,8),true,(5929/20000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 37, 63],⟨areaIndex (3,7,9),false,(528131/1000000)⟩⟩, .regular ⟨.polynomial 29,[54, 5, 6],⟨areaIndex (1,4,5),true,(9407/31250)⟩⟩,
   .regular ⟨.polynomial 30,[6, 54, 5],⟨areaIndex (1,5,8),true,(12789/40000)⟩⟩, .regular ⟨.polynomial 31,[19, 51, 47],⟨areaIndex (2,3,4),true,(4537/15625)⟩⟩,
   .regular ⟨.polynomial 32,[20, 50, 47],⟨areaIndex (2,3,7),true,(4537/15625)⟩⟩, .regular ⟨.polynomial 33,[16, 52, 10],⟨areaIndex (2,4,5),true,(312649/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[53, 52, 9],⟨areaIndex (2,5,8),true,(60141/200000)⟩⟩, .regular ⟨.polynomial 35,[50, 26, 49],⟨areaIndex (3,7,9),true,(148593/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(148593/500000)⟩, ⟨areaIndex (2,5,8),true,(60141/200000)⟩, ⟨areaIndex (2,4,5),true,(312649/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(4537/15625)⟩, ⟨areaIndex (2,3,4),true,(4537/15625)⟩, ⟨areaIndex (1,5,8),true,(12789/40000)⟩,
   ⟨areaIndex (1,4,5),true,(9407/31250)⟩, ⟨areaIndex (3,7,9),false,(528131/1000000)⟩, ⟨areaIndex (0,2,8),true,(5929/20000)⟩,
   ⟨areaIndex (0,1,8),true,(306069/1000000)⟩, ⟨areaIndex (0,1,8),false,(24509/40000)⟩, ⟨areaIndex (5,7,8),true,(22941/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[32],⟨areaIndex (1,2,5),true,(91259/500000)⟩⟩, .regular ⟨.polynomial 37,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (2,4,5),false,(11088/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[52, 66, 28, 12, 80, 33],⟨areaIndex (3,8,9),true,(55663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[53, 67, 29, 13, 80, 10, 57],⟨areaIndex (4,5,8),true,(25339/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[53, 66, 80, 20, 13, 22, 61],⟨areaIndex (2,7,8),true,(60729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[16, 66, 78, 21, 27, 71, 29],⟨areaIndex (3,5,7),true,(58429/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[53, 1, 79, 23, 83, 9, 2],⟨areaIndex (4,5,7),true,(5279/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[53, 8, 79, 22, 89, 28],⟨areaIndex (0,2,7),true,(28441/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[54, 9, 80, 23, 94, 41, 75],⟨areaIndex (1,2,7),true,(21227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[55, 10, 81, 24, 59, 40],⟨areaIndex (1,3,7),false,(535177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[56, 7, 81, 36, 56],⟨areaIndex (0,3,8),false,(190367/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(190367/500000)⟩, ⟨areaIndex (1,3,7),false,(535177/1000000)⟩, ⟨areaIndex (1,2,7),true,(21227/200000)⟩,
   ⟨areaIndex (0,2,7),true,(28441/250000)⟩, ⟨areaIndex (4,5,7),true,(5279/40000)⟩, ⟨areaIndex (3,5,7),true,(58429/250000)⟩,
   ⟨areaIndex (2,7,8),true,(60729/500000)⟩, ⟨areaIndex (4,5,8),true,(25339/200000)⟩, ⟨areaIndex (3,8,9),true,(55663/500000)⟩,
   ⟨areaIndex (2,4,5),false,(11088/15625)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(91259/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[57, 8, 82, 37, 97, 44, 78],⟨areaIndex (1,2,8),true,(126267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[56, 36, 18, 76, 45, 72],⟨areaIndex (2,3,8),true,(54513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[3, 65, 74, 77, 79, 7],⟨areaIndex (3,5,8),true,(9239/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[55, 7, 27, 76, 2, 71, 16],⟨areaIndex (2,7,8),true,(125067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[55, 68, 72, 2, 6, 80, 77],⟨areaIndex (1,7,8),true,(24223/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 10, 72, 20, 102, 101, 100],⟨areaIndex (0,1,7),true,(156187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[16, 11, 73, 21, 17, 83],⟨areaIndex (1,5,7),true,(132097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[17, 4, 20, 5, 17],⟨areaIndex (2,5,8),false,(306597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[27, 70, 16, 71, 34, 97],⟨areaIndex (0,3,8),true,(38453/250000)⟩⟩, .regular ⟨.polynomial 39,[3, 93, 4],⟨areaIndex (0,1,8),true,(185151/500000)⟩⟩,
   .regular ⟨.polynomial 40,[67, 1, 18],⟨areaIndex (0,8,9),false,(252961/500000)⟩⟩, .regular ⟨.polynomial 41,[86, 6, 74],⟨areaIndex (1,3,7),true,(61423/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(61423/200000)⟩, ⟨areaIndex (0,8,9),false,(252961/500000)⟩, ⟨areaIndex (0,1,8),true,(185151/500000)⟩,
   ⟨areaIndex (0,3,8),true,(38453/250000)⟩, ⟨areaIndex (2,5,8),false,(306597/500000)⟩, ⟨areaIndex (1,5,7),true,(132097/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(156187/1000000)⟩, ⟨areaIndex (1,7,8),true,(24223/200000)⟩, ⟨areaIndex (2,7,8),true,(125067/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(9239/50000)⟩, ⟨areaIndex (2,3,8),true,(54513/500000)⟩, ⟨areaIndex (1,2,8),true,(126267/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[85, 5, 16],⟨areaIndex (1,4,5),true,(22317/62500)⟩⟩, .regular ⟨.polynomial 43,[11, 81, 77],⟨areaIndex (2,3,4),true,(147513/500000)⟩⟩,
   .regular ⟨.polynomial 44,[45, 81, 18],⟨areaIndex (2,4,5),true,(17431/50000)⟩⟩, .regular ⟨.polynomial 2,[6, 98, 104, 99, 4],⟨areaIndex (0,3,7),true,(155847/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[27, 85, 94, 87, 64],⟨areaIndex (1,2,3),true,(93629/500000)⟩⟩, .regular ⟨.polynomial 5,[113, 86, 106, 0, 76],⟨areaIndex (1,3,9),true,(108907/500000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 0, 107, 93, 79],⟨areaIndex (3,8,9),true,(116423/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 0, 108, 82, 38],⟨areaIndex (0,3,8),true,(156563/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 17, 95, 91, 75],⟨areaIndex (2,3,8),true,(113823/1000000)⟩⟩, .regular ⟨.polynomial 13,[116, 92, 54, 32, 76],⟨areaIndex (0,2,5),true,(100157/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 87, 110, 93, 31],⟨areaIndex (0,3,5),true,(121851/1000000)⟩⟩, .regular ⟨.polynomial 46,[107, 4, 105, 86, 23],⟨areaIndex (7,8,9),true,(24147/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(24147/250000)⟩, ⟨areaIndex (0,3,5),true,(121851/1000000)⟩, ⟨areaIndex (0,2,5),true,(100157/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(113823/1000000)⟩, ⟨areaIndex (0,3,8),true,(156563/1000000)⟩, ⟨areaIndex (3,8,9),true,(116423/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(108907/500000)⟩, ⟨areaIndex (1,2,3),true,(93629/500000)⟩, ⟨areaIndex (0,3,7),true,(155847/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(17431/50000)⟩, ⟨areaIndex (2,3,4),true,(147513/500000)⟩, ⟨areaIndex (1,4,5),true,(22317/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[10, 110, 89, 27, 9, 8, 34],⟨areaIndex (0,4,7),true,(101817/1000000)⟩⟩, .regular ⟨.polynomial 19,[3, 13, 92, 121, 111, 8, 80],⟨areaIndex (0,2,7),true,(114801/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[89, 4, 110, 97, 6, 93, 18],⟨areaIndex (0,3,7),true,(4119/25000)⟩⟩, .regular ⟨.polynomial 48,[108, 32, 100, 98, 29, 92, 82],⟨areaIndex (2,4,7),true,(33413/250000)⟩⟩,
   .regular ⟨.polynomial 25,[89, 8, 103],⟨areaIndex (0,1,8),false,(148143/250000)⟩⟩, .regular ⟨.polynomial 27,[3, 113, 25],⟨areaIndex (0,2,8),true,(83217/250000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 87, 113],⟨areaIndex (3,7,9),false,(5133/10000)⟩⟩, .regular ⟨.polynomial 49,[115, 114, 7],⟨areaIndex (0,8,9),true,(70647/250000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 100, 96],⟨areaIndex (2,3,4),true,(299823/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 29, 96],⟨areaIndex (2,3,7),true,(33189/100000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 101, 38],⟨areaIndex (2,4,5),true,(358627/1000000)⟩⟩, .regular ⟨.polynomial 35,[98, 16, 11],⟨areaIndex (3,7,9),true,(306011/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(306011/1000000)⟩, ⟨areaIndex (2,4,5),true,(358627/1000000)⟩, ⟨areaIndex (2,3,7),true,(33189/100000)⟩,
   ⟨areaIndex (2,3,4),true,(299823/1000000)⟩, ⟨areaIndex (0,8,9),true,(70647/250000)⟩, ⟨areaIndex (3,7,9),false,(5133/10000)⟩,
   ⟨areaIndex (0,2,8),true,(83217/250000)⟩, ⟨areaIndex (0,1,8),false,(148143/250000)⟩, ⟨areaIndex (2,4,7),true,(33413/250000)⟩,
   ⟨areaIndex (0,3,7),true,(4119/25000)⟩, ⟨areaIndex (0,2,7),true,(114801/1000000)⟩, ⟨areaIndex (0,4,7),true,(101817/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 36,[19],⟨areaIndex (1,2,5),true,(93629/500000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (2,4,5),false,(700177/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3],⟨areaIndex (2,3,4),false,(641373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[100, 114, 19, 29, 132, 22],⟨areaIndex (2,3,8),true,(57001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[101, 115, 20, 30, 18, 3, 50],⟨areaIndex (2,5,8),false,(592341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[102, 116, 21, 31, 130, 23],⟨areaIndex (3,8,9),true,(23427/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[103, 117, 22, 32, 130, 29, 107],⟨areaIndex (4,5,8),true,(71047/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[103, 116, 18, 37, 13, 42, 111],⟨areaIndex (2,7,8),true,(65471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[15, 39, 128, 38, 21, 121, 41],⟨areaIndex (3,5,7),true,(249517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[16, 40, 129, 39, 133, 32, 2],⟨areaIndex (4,5,7),true,(18423/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[103, 10, 129, 19, 139, 78],⟨areaIndex (0,2,7),true,(58231/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[104, 11, 130, 20, 144, 30, 125],⟨areaIndex (1,2,7),true,(13347/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(13347/125000)⟩, ⟨areaIndex (0,2,7),true,(58231/500000)⟩, ⟨areaIndex (4,5,7),true,(18423/125000)⟩,
   ⟨areaIndex (3,5,7),true,(249517/1000000)⟩, ⟨areaIndex (2,7,8),true,(65471/500000)⟩, ⟨areaIndex (4,5,8),true,(71047/500000)⟩,
   ⟨areaIndex (3,8,9),true,(23427/200000)⟩, ⟨areaIndex (2,5,8),false,(592341/1000000)⟩, ⟨areaIndex (2,3,8),true,(57001/500000)⟩,
   ⟨areaIndex (2,3,4),false,(641373/1000000)⟩, ⟨areaIndex (2,4,5),false,(700177/1000000)⟩, ⟨areaIndex (1,2,5),true,(93629/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[105, 12, 131, 21, 109, 30],⟨areaIndex (1,3,7),false,(514073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[106, 7, 17, 29, 106],⟨areaIndex (0,3,8),false,(371337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[107, 8, 18, 30, 147, 33, 128],⟨areaIndex (1,2,8),true,(64233/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[2, 114, 46, 126, 128, 6],⟨areaIndex (3,5,8),true,(7809/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[3, 115, 47, 127, 39, 117, 6],⟨areaIndex (4,5,8),true,(150611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[14, 117, 121, 13, 5, 41, 126],⟨areaIndex (1,7,8),true,(31511/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[64, 9, 121, 20, 151, 150, 149],⟨areaIndex (0,1,7),true,(156293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[65, 10, 122, 21, 18, 132],⟨areaIndex (1,5,7),true,(136581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[25, 32, 14, 119, 29, 145],⟨areaIndex (0,3,8),true,(163337/1000000)⟩⟩, .regular ⟨.polynomial 39,[2, 141, 3],⟨areaIndex (0,1,8),true,(375337/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 142, 14],⟨areaIndex (0,2,8),true,(85101/250000)⟩⟩, .regular ⟨.polynomial 41,[134, 5, 122],⟨areaIndex (1,3,7),true,(78011/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(78011/250000)⟩, ⟨areaIndex (0,2,8),true,(85101/250000)⟩, ⟨areaIndex (0,1,8),true,(375337/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(163337/1000000)⟩, ⟨areaIndex (1,5,7),true,(136581/1000000)⟩, ⟨areaIndex (0,1,7),true,(156293/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(31511/250000)⟩, ⟨areaIndex (4,5,8),true,(150611/1000000)⟩, ⟨areaIndex (3,5,8),true,(7809/40000)⟩,
   ⟨areaIndex (1,2,8),true,(64233/500000)⟩, ⟨areaIndex (0,3,8),false,(371337/1000000)⟩, ⟨areaIndex (1,3,7),false,(514073/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 42,[133, 4, 14],⟨areaIndex (1,4,5),true,(75393/200000)⟩⟩, .regular ⟨.polynomial 43,[21, 129, 125],⟨areaIndex (2,3,4),true,(150001/500000)⟩⟩,
   .regular ⟨.polynomial 44,[34, 129, 16],⟨areaIndex (2,4,5),true,(93509/250000)⟩⟩, .regular ⟨.polynomial 3,[26, 132, 141, 134, 111],⟨areaIndex (1,2,3),true,(37627/200000)⟩⟩,
   .regular ⟨.polynomial 5,[160, 133, 153, 0, 123],⟨areaIndex (1,3,9),true,(43699/200000)⟩⟩, .regular ⟨.polynomial 8,[8, 0, 154, 140, 126],⟨areaIndex (3,8,9),true,(119019/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 0, 155, 129, 35],⟨areaIndex (0,3,8),true,(81971/500000)⟩⟩, .regular ⟨.polynomial 11,[3, 15, 142, 138, 122],⟨areaIndex (2,3,8),true,(11599/100000)⟩⟩,
   .regular ⟨.polynomial 13,[163, 139, 45, 31, 123],⟨areaIndex (0,2,5),true,(50911/500000)⟩⟩, .regular ⟨.polynomial 45,[0, 134, 157, 140, 31],⟨areaIndex (0,3,5),true,(123717/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[154, 4, 38, 133, 20],⟨areaIndex (7,8,9),true,(100581/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 157, 136, 24, 8, 44, 81],⟨areaIndex (0,4,7),true,(110647/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(110647/1000000)⟩, ⟨areaIndex (7,8,9),true,(100581/1000000)⟩, ⟨areaIndex (0,3,5),true,(123717/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(50911/500000)⟩, ⟨areaIndex (2,3,8),true,(11599/100000)⟩, ⟨areaIndex (0,3,8),true,(81971/500000)⟩,
   ⟨areaIndex (3,8,9),true,(119019/1000000)⟩, ⟨areaIndex (1,3,9),true,(43699/200000)⟩, ⟨areaIndex (1,2,3),true,(37627/200000)⟩,
   ⟨areaIndex (2,4,5),true,(93509/250000)⟩, ⟨areaIndex (2,3,4),true,(150001/500000)⟩, ⟨areaIndex (1,4,5),true,(75393/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 21,[135, 3, 156, 143, 5, 139, 31],⟨areaIndex (0,3,7),true,(8599/50000)⟩⟩, .regular ⟨.polynomial 48,[154, 28, 146, 144, 25, 138, 128],⟨areaIndex (2,4,7),true,(34189/250000)⟩⟩,
   .regular ⟨.polynomial 25,[135, 7, 149],⟨areaIndex (0,1,8),false,(585193/1000000)⟩⟩, .regular ⟨.polynomial 28,[2, 132, 158],⟨areaIndex (3,7,9),false,(3163/6250)⟩⟩,
   .regular ⟨.polynomial 49,[160, 159, 5],⟨areaIndex (0,8,9),true,(286581/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 145, 141],⟨areaIndex (2,3,4),true,(30199/100000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 34, 141],⟨areaIndex (2,3,7),true,(84983/250000)⟩⟩, .regular ⟨.polynomial 33,[5, 146, 33],⟨areaIndex (2,4,5),true,(18857/50000)⟩⟩,
   .regular ⟨.polynomial 35,[143, 14, 9],⟨areaIndex (3,7,9),true,(1563/5000)⟩⟩, .regular ⟨.polynomial 36,[17],⟨areaIndex (1,2,5),true,(37627/200000)⟩⟩,
   .regular ⟨.polynomial 38,[4],⟨areaIndex (2,4,5),false,(69801/100000)⟩⟩, .regular ⟨.polynomial 38,[3],⟨areaIndex (2,3,4),false,(31143/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(31143/50000)⟩, ⟨areaIndex (2,4,5),false,(69801/100000)⟩, ⟨areaIndex (1,2,5),true,(37627/200000)⟩,
   ⟨areaIndex (3,7,9),true,(1563/5000)⟩, ⟨areaIndex (2,4,5),true,(18857/50000)⟩, ⟨areaIndex (2,3,7),true,(84983/250000)⟩,
   ⟨areaIndex (2,3,4),true,(30199/100000)⟩, ⟨areaIndex (0,8,9),true,(286581/1000000)⟩, ⟨areaIndex (3,7,9),false,(3163/6250)⟩,
   ⟨areaIndex (0,1,8),false,(585193/1000000)⟩, ⟨areaIndex (2,4,7),true,(34189/250000)⟩, ⟨areaIndex (0,3,7),true,(8599/50000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[145, 159, 17, 26, 15, 2, 94],⟨areaIndex (2,5,8),false,(291199/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[146, 160, 18, 27, 174, 20],⟨areaIndex (3,8,9),true,(14897/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[146, 159, 14, 31, 27, 35, 154],⟨areaIndex (2,7,8),true,(13277/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[12, 33, 171, 32, 17, 164, 35],⟨areaIndex (3,5,7),true,(254999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[13, 34, 172, 33, 176, 27, 35],⟨areaIndex (4,5,7),true,(76757/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[146, 8, 172, 16, 182, 121],⟨areaIndex (0,2,7),true,(7361/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[147, 9, 173, 17, 187, 26, 168],⟨areaIndex (1,2,7),true,(53467/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[148, 10, 174, 18, 152, 26],⟨areaIndex (1,3,7),false,(125999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[149, 6, 15, 25, 149],⟨areaIndex (0,3,8),false,(365303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[150, 7, 16, 26, 190, 29, 171],⟨areaIndex (1,2,8),true,(8081/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[2, 157, 40, 169, 171, 6],⟨areaIndex (3,5,8),true,(10007/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[3, 158, 41, 170, 34, 160, 6],⟨areaIndex (4,5,8),true,(31313/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(31313/200000)⟩, ⟨areaIndex (3,5,8),true,(10007/50000)⟩, ⟨areaIndex (1,2,8),true,(8081/62500)⟩,
   ⟨areaIndex (0,3,8),false,(365303/1000000)⟩, ⟨areaIndex (1,3,7),false,(125999/250000)⟩, ⟨areaIndex (1,2,7),true,(53467/500000)⟩,
   ⟨areaIndex (0,2,7),true,(7361/62500)⟩, ⟨areaIndex (4,5,7),true,(76757/500000)⟩, ⟨areaIndex (3,5,7),true,(254999/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(13277/100000)⟩, ⟨areaIndex (3,8,9),true,(14897/125000)⟩, ⟨areaIndex (2,5,8),false,(291199/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 160, 164, 28, 5, 36, 169],⟨areaIndex (1,7,8),true,(63893/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[107, 9, 164, 18, 194, 193, 192],⟨areaIndex (0,1,7),true,(156329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[108, 10, 165, 19, 16, 175],⟨areaIndex (1,5,7),true,(137959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[23, 28, 13, 162, 26, 188],⟨areaIndex (0,3,8),true,(5251/31250)⟩⟩,
   .regular ⟨.polynomial 39,[2, 184, 3],⟨areaIndex (0,1,8),true,(75423/200000)⟩⟩, .regular ⟨.polynomial 50,[11, 185, 14],⟨areaIndex (0,2,8),true,(171773/500000)⟩⟩,
   .regular ⟨.polynomial 41,[177, 5, 165],⟨areaIndex (1,3,7),true,(156893/500000)⟩⟩, .regular ⟨.polynomial 42,[176, 4, 14],⟨areaIndex (1,4,5),true,(384473/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[30, 171, 15],⟨areaIndex (2,4,5),true,(38327/100000)⟩⟩, .regular ⟨.polynomial 3,[23, 174, 183, 176, 153],⟨areaIndex (1,2,3),true,(188297/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[202, 175, 195, 0, 165],⟨areaIndex (1,3,9),true,(218621/1000000)⟩⟩, .regular ⟨.polynomial 8,[7, 0, 196, 182, 168],⟨areaIndex (3,8,9),true,(60131/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(60131/500000)⟩, ⟨areaIndex (1,3,9),true,(218621/1000000)⟩, ⟨areaIndex (1,2,3),true,(188297/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(38327/100000)⟩, ⟨areaIndex (1,4,5),true,(384473/1000000)⟩, ⟨areaIndex (1,3,7),true,(156893/500000)⟩,
   ⟨areaIndex (0,2,8),true,(171773/500000)⟩, ⟨areaIndex (0,1,8),true,(75423/200000)⟩, ⟨areaIndex (0,3,8),true,(5251/31250)⟩,
   ⟨areaIndex (1,5,7),true,(137959/1000000)⟩, ⟨areaIndex (0,1,7),true,(156329/1000000)⟩, ⟨areaIndex (1,7,8),true,(63893/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 10,[35, 0, 197, 171, 32],⟨areaIndex (0,3,8),true,(168401/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 14, 184, 180, 164],⟨areaIndex (2,3,8),true,(23393/200000)⟩⟩,
   .regular ⟨.polynomial 13,[205, 181, 40, 28, 165],⟨areaIndex (0,2,5),true,(6393/62500)⟩⟩, .regular ⟨.polynomial 45,[0, 176, 199, 182, 28],⟨areaIndex (0,3,5),true,(31041/250000)⟩⟩,
   .regular ⟨.polynomial 46,[196, 4, 35, 175, 19],⟨areaIndex (7,8,9),true,(4143/40000)⟩⟩, .regular ⟨.polynomial 47,[35, 199, 178, 23, 8, 40, 123],⟨areaIndex (0,4,7),true,(57857/500000)⟩⟩,
   .regular ⟨.polynomial 21,[177, 3, 198, 185, 5, 181, 29],⟨areaIndex (0,3,7),true,(87851/500000)⟩⟩, .regular ⟨.polynomial 48,[196, 27, 188, 186, 24, 180, 170],⟨areaIndex (2,4,7),true,(137827/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[177, 7, 191],⟨areaIndex (0,1,8),false,(290367/500000)⟩⟩, .regular ⟨.polynomial 28,[2, 174, 200],⟨areaIndex (3,7,9),false,(251179/500000)⟩⟩,
   .regular ⟨.polynomial 49,[202, 201, 5],⟨areaIndex (0,8,9),true,(11583/40000)⟩⟩, .regular ⟨.polynomial 31,[9, 187, 183],⟨areaIndex (2,3,4),true,(60593/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(60593/200000)⟩, ⟨areaIndex (0,8,9),true,(11583/40000)⟩, ⟨areaIndex (3,7,9),false,(251179/500000)⟩,
   ⟨areaIndex (0,1,8),false,(290367/500000)⟩, ⟨areaIndex (2,4,7),true,(137827/1000000)⟩, ⟨areaIndex (0,3,7),true,(87851/500000)⟩,
   ⟨areaIndex (0,4,7),true,(57857/500000)⟩, ⟨areaIndex (7,8,9),true,(4143/40000)⟩, ⟨areaIndex (0,3,5),true,(31041/250000)⟩,
   ⟨areaIndex (0,2,5),true,(6393/62500)⟩, ⟨areaIndex (2,3,8),true,(23393/200000)⟩, ⟨areaIndex (0,3,8),true,(168401/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 32,[10, 33, 183],⟨areaIndex (2,3,7),true,(68547/200000)⟩⟩, .regular ⟨.polynomial 33,[5, 188, 32],⟨areaIndex (2,4,5),true,(384341/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[185, 14, 9],⟨areaIndex (3,7,9),true,(316837/1000000)⟩⟩, .regular ⟨.polynomial 36,[17],⟨areaIndex (1,2,5),true,(188297/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4],⟨areaIndex (2,4,5),false,(139407/200000)⟩⟩, .regular ⟨.polynomial 38,[3],⟨areaIndex (2,3,4),false,(615659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[187, 201, 17, 25, 15, 2, 136],⟨areaIndex (2,5,8),false,(115303/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[188, 202, 18, 26, 216, 20],⟨areaIndex (3,8,9),true,(60179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[188, 201, 14, 30, 26, 34, 196],⟨areaIndex (2,7,8),true,(133609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[12, 32, 213, 31, 17, 206, 34],⟨areaIndex (3,5,7),true,(257589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[13, 33, 214, 32, 218, 26, 34],⟨areaIndex (4,5,7),true,(39197/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[188, 8, 214, 16, 224, 163],⟨areaIndex (0,2,7),true,(118453/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(118453/1000000)⟩, ⟨areaIndex (4,5,7),true,(39197/250000)⟩, ⟨areaIndex (3,5,7),true,(257589/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(133609/1000000)⟩, ⟨areaIndex (3,8,9),true,(60179/500000)⟩, ⟨areaIndex (2,5,8),false,(115303/200000)⟩,
   ⟨areaIndex (2,3,4),false,(615659/1000000)⟩, ⟨areaIndex (2,4,5),false,(139407/200000)⟩, ⟨areaIndex (1,2,5),true,(188297/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(316837/1000000)⟩, ⟨areaIndex (2,4,5),true,(384341/1000000)⟩, ⟨areaIndex (2,3,7),true,(68547/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[189, 9, 215, 17, 229, 26, 210],⟨areaIndex (1,2,7),true,(53493/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[190, 10, 216, 18, 194, 26],⟨areaIndex (1,3,7),false,(498847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[191, 6, 15, 25, 191],⟨areaIndex (0,3,8),false,(361127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[192, 7, 16, 26, 232, 29, 213],⟨areaIndex (1,2,8),true,(16217/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[2, 199, 39, 211, 213, 6],⟨areaIndex (3,5,8),true,(3167/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[3, 200, 40, 212, 33, 202, 6],⟨areaIndex (4,5,8),true,(159231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 202, 206, 28, 5, 35, 211],⟨areaIndex (1,7,8),true,(8029/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[149, 9, 206, 18, 236, 235, 234],⟨areaIndex (0,1,7),true,(156347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[150, 10, 207, 19, 16, 217],⟨areaIndex (1,5,7),true,(69271/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[23, 28, 13, 204, 26, 230],⟨areaIndex (0,3,8),true,(170573/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 226, 3],⟨areaIndex (0,1,8),true,(377811/1000000)⟩⟩, .regular ⟨.polynomial 50,[11, 227, 14],⟨areaIndex (0,2,8),true,(172531/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(172531/500000)⟩, ⟨areaIndex (0,1,8),true,(377811/1000000)⟩, ⟨areaIndex (0,3,8),true,(170573/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(69271/500000)⟩, ⟨areaIndex (0,1,7),true,(156347/1000000)⟩, ⟨areaIndex (1,7,8),true,(8029/62500)⟩,
   ⟨areaIndex (4,5,8),true,(159231/1000000)⟩, ⟨areaIndex (3,5,8),true,(3167/15625)⟩, ⟨areaIndex (1,2,8),true,(16217/125000)⟩,
   ⟨areaIndex (0,3,8),false,(361127/1000000)⟩, ⟨areaIndex (1,3,7),false,(498847/1000000)⟩, ⟨areaIndex (1,2,7),true,(53493/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 41,[219, 5, 207],⟨areaIndex (1,3,7),true,(9827/31250)⟩⟩, .regular ⟨.polynomial 42,[218, 4, 14],⟨areaIndex (1,4,5),true,(38833/100000)⟩⟩,
   .regular ⟨.polynomial 44,[30, 213, 15],⟨areaIndex (2,4,5),true,(77523/200000)⟩⟩, .regular ⟨.polynomial 3,[23, 216, 225, 218, 195],⟨areaIndex (1,2,3),true,(188327/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[244, 217, 237, 0, 207],⟨areaIndex (1,3,9),true,(43729/200000)⟩⟩, .regular ⟨.polynomial 8,[7, 0, 238, 224, 210],⟨areaIndex (3,8,9),true,(120927/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 0, 239, 213, 32],⟨areaIndex (0,3,8),true,(42693/250000)⟩⟩, .regular ⟨.polynomial 11,[3, 14, 226, 222, 206],⟨areaIndex (2,3,8),true,(5873/50000)⟩⟩,
   .regular ⟨.polynomial 13,[247, 223, 40, 28, 207],⟨areaIndex (0,2,5),true,(51197/500000)⟩⟩, .regular ⟨.polynomial 45,[0, 218, 241, 224, 28],⟨areaIndex (0,3,5),true,(124351/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[238, 4, 35, 217, 19],⟨areaIndex (7,8,9),true,(21143/200000)⟩⟩, .regular ⟨.polynomial 47,[35, 241, 220, 23, 8, 40, 165],⟨areaIndex (0,4,7),true,(59149/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(59149/500000)⟩, ⟨areaIndex (7,8,9),true,(21143/200000)⟩, ⟨areaIndex (0,3,5),true,(124351/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(51197/500000)⟩, ⟨areaIndex (2,3,8),true,(5873/50000)⟩, ⟨areaIndex (0,3,8),true,(42693/250000)⟩,
   ⟨areaIndex (3,8,9),true,(120927/1000000)⟩, ⟨areaIndex (1,3,9),true,(43729/200000)⟩, ⟨areaIndex (1,2,3),true,(188327/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(77523/200000)⟩, ⟨areaIndex (1,4,5),true,(38833/100000)⟩, ⟨areaIndex (1,3,7),true,(9827/31250)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 21,[219, 3, 240, 227, 5, 223, 29],⟨areaIndex (0,3,7),true,(35579/200000)⟩⟩, .regular ⟨.polynomial 48,[238, 27, 230, 228, 24, 222, 212],⟨areaIndex (2,4,7),true,(138331/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[219, 7, 233],⟨areaIndex (0,1,8),false,(578363/1000000)⟩⟩, .regular ⟨.polynomial 28,[2, 216, 242],⟨areaIndex (3,7,9),false,(100033/200000)⟩⟩,
   .regular ⟨.polynomial 49,[244, 243, 5],⟨areaIndex (0,8,9),true,(58343/200000)⟩⟩, .regular ⟨.polynomial 31,[9, 229, 225],⟨areaIndex (2,3,4),true,(15173/50000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 33, 225],⟨areaIndex (2,3,7),true,(344069/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 230, 32],⟨areaIndex (2,4,5),true,(388119/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[227, 14, 9],⟨areaIndex (3,7,9),true,(159821/500000)⟩⟩, .regular ⟨.polynomial 36,[17],⟨areaIndex (1,2,5),true,(188327/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4],⟨areaIndex (2,4,5),false,(34827/50000)⟩⟩, .regular ⟨.polynomial 38,[3],⟨areaIndex (2,3,4),false,(611881/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(611881/1000000)⟩, ⟨areaIndex (2,4,5),false,(34827/50000)⟩, ⟨areaIndex (1,2,5),true,(188327/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(159821/500000)⟩, ⟨areaIndex (2,4,5),true,(388119/1000000)⟩, ⟨areaIndex (2,3,7),true,(344069/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(15173/50000)⟩, ⟨areaIndex (0,8,9),true,(58343/200000)⟩, ⟨areaIndex (3,7,9),false,(100033/200000)⟩,
   ⟨areaIndex (0,1,8),false,(578363/1000000)⟩, ⟨areaIndex (2,4,7),true,(138331/1000000)⟩, ⟨areaIndex (0,3,7),true,(35579/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[229, 243, 17, 25, 15, 2, 178],⟨areaIndex (2,5,8),false,(286707/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[230, 244, 18, 26, 258, 20],⟨areaIndex (3,8,9),true,(60489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[230, 243, 14, 30, 26, 34, 238],⟨areaIndex (2,7,8),true,(8377/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[12, 32, 255, 31, 17, 248, 34],⟨areaIndex (3,5,7),true,(129467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[13, 33, 256, 32, 260, 26, 34],⟨areaIndex (4,5,7),true,(19799/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[230, 8, 256, 16, 266, 205],⟨areaIndex (0,2,7),true,(29713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[231, 9, 257, 17, 271, 26, 252],⟨areaIndex (1,2,7),true,(26753/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[232, 10, 258, 18, 236, 26],⟨areaIndex (1,3,7),false,(19833/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[233, 6, 15, 25, 233],⟨areaIndex (0,3,8),false,(358367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[234, 7, 16, 26, 274, 29, 255],⟨areaIndex (1,2,8),true,(4063/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[2, 241, 39, 253, 255, 6],⟨areaIndex (3,5,8),true,(12761/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[3, 242, 40, 254, 33, 244, 6],⟨areaIndex (4,5,8),true,(160659/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(160659/1000000)⟩, ⟨areaIndex (3,5,8),true,(12761/62500)⟩, ⟨areaIndex (1,2,8),true,(4063/31250)⟩,
   ⟨areaIndex (0,3,8),false,(358367/1000000)⟩, ⟨areaIndex (1,3,7),false,(19833/40000)⟩, ⟨areaIndex (1,2,7),true,(26753/250000)⟩,
   ⟨areaIndex (0,2,7),true,(29713/250000)⟩, ⟨areaIndex (4,5,7),true,(19799/125000)⟩, ⟨areaIndex (3,5,7),true,(129467/500000)⟩,
   ⟨areaIndex (2,7,8),true,(8377/62500)⟩, ⟨areaIndex (3,8,9),true,(60489/500000)⟩, ⟨areaIndex (2,5,8),false,(286707/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 244, 248, 28, 5, 35, 253],⟨areaIndex (1,7,8),true,(12879/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[191, 9, 248, 18, 278, 277, 276],⟨areaIndex (0,1,7),true,(31271/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[192, 10, 249, 19, 16, 259],⟨areaIndex (1,5,7),true,(13883/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[23, 28, 13, 246, 26, 272],⟨areaIndex (0,3,8),true,(172069/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 268, 3],⟨areaIndex (0,1,8),true,(75629/200000)⟩⟩, .regular ⟨.polynomial 50,[11, 269, 14],⟨areaIndex (0,2,8),true,(86471/250000)⟩⟩,
   .regular ⟨.polynomial 41,[261, 5, 249],⟨areaIndex (1,3,7),true,(31479/100000)⟩⟩, .regular ⟨.polynomial 42,[260, 4, 14],⟨areaIndex (1,4,5),true,(195111/500000)⟩⟩,
   .regular ⟨.polynomial 44,[30, 255, 15],⟨areaIndex (2,4,5),true,(389723/1000000)⟩⟩, .regular ⟨.polynomial 3,[23, 258, 267, 260, 237],⟨areaIndex (1,2,3),true,(188333/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[286, 259, 279, 0, 249],⟨areaIndex (1,3,9),true,(218649/1000000)⟩⟩, .regular ⟨.polynomial 8,[7, 0, 280, 266, 252],⟨areaIndex (3,8,9),true,(30329/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(30329/250000)⟩, ⟨areaIndex (1,3,9),true,(218649/1000000)⟩, ⟨areaIndex (1,2,3),true,(188333/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(389723/1000000)⟩, ⟨areaIndex (1,4,5),true,(195111/500000)⟩, ⟨areaIndex (1,3,7),true,(31479/100000)⟩,
   ⟨areaIndex (0,2,8),true,(86471/250000)⟩, ⟨areaIndex (0,1,8),true,(75629/200000)⟩, ⟨areaIndex (0,3,8),true,(172069/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(13883/100000)⟩, ⟨areaIndex (0,1,7),true,(31271/200000)⟩, ⟨areaIndex (1,7,8),true,(12879/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 10,[35, 0, 281, 255, 32],⟨areaIndex (0,3,8),true,(17219/100000)⟩⟩, .regular ⟨.polynomial 11,[3, 14, 268, 264, 248],⟨areaIndex (2,3,8),true,(58873/500000)⟩⟩,
   .regular ⟨.polynomial 13,[289, 265, 40, 28, 249],⟨areaIndex (0,2,5),true,(51217/500000)⟩⟩, .regular ⟨.polynomial 45,[0, 260, 283, 266, 28],⟨areaIndex (0,3,5),true,(24889/200000)⟩⟩,
   .regular ⟨.polynomial 46,[280, 4, 35, 259, 19],⟨areaIndex (7,8,9),true,(21437/200000)⟩⟩, .regular ⟨.polynomial 47,[35, 283, 262, 23, 8, 40, 207],⟨areaIndex (0,4,7),true,(5987/50000)⟩⟩,
   .regular ⟨.polynomial 21,[261, 3, 282, 269, 5, 265, 29],⟨areaIndex (0,3,7),true,(179093/1000000)⟩⟩, .regular ⟨.polynomial 48,[280, 27, 272, 270, 24, 264, 254],⟨areaIndex (2,4,7),true,(4331/31250)⟩⟩,
   .regular ⟨.polynomial 25,[261, 7, 275],⟨areaIndex (0,1,8),false,(115389/200000)⟩⟩, .regular ⟨.polynomial 28,[2, 258, 284],⟨areaIndex (3,7,9),false,(498967/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[286, 285, 5],⟨areaIndex (0,8,9),true,(58637/200000)⟩⟩, .regular ⟨.polynomial 31,[9, 271, 267],⟨areaIndex (2,3,4),true,(151873/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(151873/500000)⟩, ⟨areaIndex (0,8,9),true,(58637/200000)⟩, ⟨areaIndex (3,7,9),false,(498967/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(115389/200000)⟩, ⟨areaIndex (2,4,7),true,(4331/31250)⟩, ⟨areaIndex (0,3,7),true,(179093/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(5987/50000)⟩, ⟨areaIndex (7,8,9),true,(21437/200000)⟩, ⟨areaIndex (0,3,5),true,(24889/200000)⟩,
   ⟨areaIndex (0,2,5),true,(51217/500000)⟩, ⟨areaIndex (2,3,8),true,(58873/500000)⟩, ⟨areaIndex (0,3,8),true,(17219/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 32,[10, 33, 267],⟨areaIndex (2,3,7),true,(172389/500000)⟩⟩, .regular ⟨.polynomial 33,[5, 272, 32],⟨areaIndex (2,4,5),true,(12187/31250)⟩⟩,
   .regular ⟨.polynomial 35,[269, 14, 9],⟨areaIndex (3,7,9),true,(321501/1000000)⟩⟩, .regular ⟨.polynomial 36,[17],⟨areaIndex (1,2,5),true,(188333/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4],⟨areaIndex (2,4,5),false,(348127/500000)⟩⟩, .regular ⟨.polynomial 38,[3],⟨areaIndex (2,3,4),false,(19063/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[271, 285, 17, 25, 15, 2, 220],⟨areaIndex (2,5,8),false,(142891/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[272, 286, 18, 26, 300, 20],⟨areaIndex (3,8,9),true,(121347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[272, 285, 14, 30, 26, 34, 280],⟨areaIndex (2,7,8),true,(134273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[12, 32, 297, 31, 17, 290, 34],⟨areaIndex (3,5,7),true,(129861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[13, 33, 298, 32, 302, 26, 34],⟨areaIndex (4,5,7),true,(79623/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[272, 8, 298, 16, 308, 247],⟨areaIndex (0,2,7),true,(11907/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(11907/100000)⟩, ⟨areaIndex (4,5,7),true,(79623/500000)⟩, ⟨areaIndex (3,5,7),true,(129861/500000)⟩,
   ⟨areaIndex (2,7,8),true,(134273/1000000)⟩, ⟨areaIndex (3,8,9),true,(121347/1000000)⟩, ⟨areaIndex (2,5,8),false,(142891/250000)⟩,
   ⟨areaIndex (2,3,4),false,(19063/31250)⟩, ⟨areaIndex (2,4,5),false,(348127/500000)⟩, ⟨areaIndex (1,2,5),true,(188333/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(321501/1000000)⟩, ⟨areaIndex (2,4,5),true,(12187/31250)⟩, ⟨areaIndex (2,3,7),true,(172389/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[273, 9, 299, 17, 313, 26, 294],⟨areaIndex (1,2,7),true,(26757/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[274, 10, 300, 18, 278, 26],⟨areaIndex (1,3,7),false,(15443/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[275, 6, 15, 25, 275],⟨areaIndex (0,3,8),false,(22283/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[276, 7, 16, 26, 316, 29, 297],⟨areaIndex (1,2,8),true,(130203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[2, 283, 39, 295, 297, 6],⟨areaIndex (3,5,8),true,(102503/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[3, 284, 40, 296, 33, 286, 6],⟨areaIndex (4,5,8),true,(161401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 286, 290, 28, 5, 35, 295],⟨areaIndex (1,7,8),true,(128951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[233, 9, 290, 18, 320, 319, 318],⟨areaIndex (0,1,7),true,(156361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[234, 10, 291, 19, 16, 301],⟨areaIndex (1,5,7),true,(27799/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[23, 28, 13, 288, 26, 314],⟨areaIndex (0,3,8),true,(86453/500000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 310, 3],⟨areaIndex (0,1,8),true,(47289/125000)⟩⟩, .regular ⟨.polynomial 50,[11, 311, 14],⟨areaIndex (0,2,8),true,(346343/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(346343/1000000)⟩, ⟨areaIndex (0,1,8),true,(47289/125000)⟩, ⟨areaIndex (0,3,8),true,(86453/500000)⟩,
   ⟨areaIndex (1,5,7),true,(27799/200000)⟩, ⟨areaIndex (0,1,7),true,(156361/1000000)⟩, ⟨areaIndex (1,7,8),true,(128951/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(161401/1000000)⟩, ⟨areaIndex (3,5,8),true,(102503/500000)⟩, ⟨areaIndex (1,2,8),true,(130203/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(22283/62500)⟩, ⟨areaIndex (1,3,7),false,(15443/31250)⟩, ⟨areaIndex (1,2,7),true,(26757/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[303, 5, 291],⟨areaIndex (1,3,7),true,(314951/1000000)⟩⟩, .regular ⟨.polynomial 42,[302, 4, 14],⟨areaIndex (1,4,5),true,(391241/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[30, 297, 15],⟨areaIndex (2,4,5),true,(195419/500000)⟩⟩, .regular ⟨.polynomial 3,[23, 300, 309, 302, 279],⟨areaIndex (1,2,3),true,(94167/500000)⟩⟩,
   .regular ⟨.polynomial 5,[328, 301, 321, 0, 291],⟨areaIndex (1,3,9),true,(4373/20000)⟩⟩, .regular ⟨.polynomial 8,[7, 0, 322, 308, 294],⟨areaIndex (3,8,9),true,(121533/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 0, 323, 297, 32],⟨areaIndex (0,3,8),true,(43243/250000)⟩⟩, .regular ⟨.polynomial 11,[3, 14, 310, 306, 290],⟨areaIndex (2,3,8),true,(58953/500000)⟩⟩,
   .regular ⟨.polynomial 13,[331, 307, 40, 28, 291],⟨areaIndex (0,2,5),true,(102453/1000000)⟩⟩, .regular ⟨.polynomial 45,[0, 302, 325, 308, 28],⟨areaIndex (0,3,5),true,(124499/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[322, 4, 35, 301, 19],⟨areaIndex (7,8,9),true,(54089/500000)⟩⟩, .regular ⟨.polynomial 47,[35, 325, 304, 23, 8, 40, 249],⟨areaIndex (0,4,7),true,(120527/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(120527/1000000)⟩, ⟨areaIndex (7,8,9),true,(54089/500000)⟩, ⟨areaIndex (0,3,5),true,(124499/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(102453/1000000)⟩, ⟨areaIndex (2,3,8),true,(58953/500000)⟩, ⟨areaIndex (0,3,8),true,(43243/250000)⟩,
   ⟨areaIndex (3,8,9),true,(121533/1000000)⟩, ⟨areaIndex (1,3,9),true,(4373/20000)⟩, ⟨areaIndex (1,2,3),true,(94167/500000)⟩,
   ⟨areaIndex (2,4,5),true,(195419/500000)⟩, ⟨areaIndex (1,4,5),true,(391241/1000000)⟩, ⟨areaIndex (1,3,7),true,(314951/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 21,[303, 3, 324, 311, 5, 307, 29],⟨areaIndex (0,3,7),true,(179803/1000000)⟩⟩, .regular ⟨.polynomial 48,[322, 27, 314, 312, 24, 306, 296],⟨areaIndex (2,4,7),true,(69373/500000)⟩⟩,
   .regular ⟨.polynomial 25,[303, 7, 317],⟨areaIndex (0,1,8),false,(576163/1000000)⟩⟩, .regular ⟨.polynomial 28,[2, 300, 326],⟨areaIndex (3,7,9),false,(498257/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[328, 327, 5],⟨areaIndex (0,8,9),true,(147089/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 313, 309],⟨areaIndex (2,3,4),true,(151953/500000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 33, 309],⟨areaIndex (2,3,7),true,(345179/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 314, 32],⟨areaIndex (2,4,5),true,(24437/62500)⟩⟩,
   .regular ⟨.polynomial 35,[311, 14, 9],⟨areaIndex (3,7,9),true,(322711/1000000)⟩⟩, .regular ⟨.polynomial 36,[17],⟨areaIndex (1,2,5),true,(94167/500000)⟩⟩,
   .regular ⟨.polynomial 38,[4],⟨areaIndex (2,4,5),false,(348047/500000)⟩⟩, .regular ⟨.polynomial 38,[3],⟨areaIndex (2,3,4),false,(38063/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(38063/62500)⟩, ⟨areaIndex (2,4,5),false,(348047/500000)⟩, ⟨areaIndex (1,2,5),true,(94167/500000)⟩,
   ⟨areaIndex (3,7,9),true,(322711/1000000)⟩, ⟨areaIndex (2,4,5),true,(24437/62500)⟩, ⟨areaIndex (2,3,7),true,(345179/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(151953/500000)⟩, ⟨areaIndex (0,8,9),true,(147089/500000)⟩, ⟨areaIndex (3,7,9),false,(498257/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(576163/1000000)⟩, ⟨areaIndex (2,4,7),true,(69373/500000)⟩, ⟨areaIndex (0,3,7),true,(179803/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[313, 327, 17, 25, 15, 2, 262],⟨areaIndex (2,5,8),false,(35659/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[314, 328, 18, 26, 342, 20],⟨areaIndex (3,8,9),true,(121551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[314, 327, 14, 30, 26, 34, 322],⟨areaIndex (2,7,8),true,(33603/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[12, 32, 339, 31, 17, 332, 34],⟨areaIndex (3,5,7),true,(260163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[13, 33, 340, 32, 344, 26, 34],⟨areaIndex (4,5,7),true,(79851/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[314, 8, 340, 16, 350, 289],⟨areaIndex (0,2,7),true,(119199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[315, 9, 341, 17, 355, 26, 336],⟨areaIndex (1,2,7),true,(107037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[316, 10, 342, 18, 320, 26],⟨areaIndex (1,3,7),false,(493199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[317, 6, 15, 25, 317],⟨areaIndex (0,3,8),false,(355331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[318, 7, 16, 26, 358, 29, 339],⟨areaIndex (1,2,8),true,(16291/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[2, 325, 39, 337, 339, 6],⟨areaIndex (3,5,8),true,(41099/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[3, 326, 40, 338, 33, 328, 6],⟨areaIndex (4,5,8),true,(32363/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(32363/200000)⟩, ⟨areaIndex (3,5,8),true,(41099/200000)⟩, ⟨areaIndex (1,2,8),true,(16291/125000)⟩,
   ⟨areaIndex (0,3,8),false,(355331/1000000)⟩, ⟨areaIndex (1,3,7),false,(493199/1000000)⟩, ⟨areaIndex (1,2,7),true,(107037/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(119199/1000000)⟩, ⟨areaIndex (4,5,7),true,(79851/500000)⟩, ⟨areaIndex (3,5,7),true,(260163/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(33603/250000)⟩, ⟨areaIndex (3,8,9),true,(121551/1000000)⟩, ⟨areaIndex (2,5,8),false,(35659/62500)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[12, 328, 332, 28, 5, 35, 337],⟨areaIndex (1,7,8),true,(129037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[275, 9, 332, 18, 362, 361, 360],⟨areaIndex (0,1,7),true,(39091/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[276, 10, 333, 19, 16, 343],⟨areaIndex (1,5,7),true,(139087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[23, 28, 13, 330, 26, 356],⟨areaIndex (0,3,8),true,(86699/500000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 352, 3],⟨areaIndex (0,1,8),true,(378401/1000000)⟩⟩, .regular ⟨.polynomial 50,[11, 353, 14],⟨areaIndex (0,2,8),true,(346611/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[345, 5, 333],⟨areaIndex (1,3,7),true,(315037/1000000)⟩⟩, .regular ⟨.polynomial 42,[344, 4, 14],⟨areaIndex (1,4,5),true,(391789/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[30, 339, 15],⟨areaIndex (2,4,5),true,(48931/125000)⟩⟩, .regular ⟨.polynomial 8,[5, 40, 362, 348, 334],⟨areaIndex (3,8,9),true,(121661/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 0, 363, 337, 30],⟨areaIndex (0,3,8),true,(86719/500000)⟩⟩, .regular ⟨.polynomial 11,[43, 12, 350, 346, 330],⟨areaIndex (2,3,8),true,(59/500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(59/500)⟩, ⟨areaIndex (0,3,8),true,(86719/500000)⟩, ⟨areaIndex (3,8,9),true,(121661/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(48931/125000)⟩, ⟨areaIndex (1,4,5),true,(391789/1000000)⟩, ⟨areaIndex (1,3,7),true,(315037/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(346611/1000000)⟩, ⟨areaIndex (0,1,8),true,(378401/1000000)⟩, ⟨areaIndex (0,3,8),true,(86699/500000)⟩,
   ⟨areaIndex (1,5,7),true,(139087/1000000)⟩, ⟨areaIndex (0,1,7),true,(39091/250000)⟩, ⟨areaIndex (1,7,8),true,(129037/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 13,[371, 347, 38, 26, 331],⟨areaIndex (0,2,5),true,(102463/1000000)⟩⟩, .regular ⟨.polynomial 45,[0, 342, 365, 348, 26],⟨areaIndex (0,3,5),true,(124529/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[362, 4, 33, 341, 17],⟨areaIndex (7,8,9),true,(27209/250000)⟩⟩, .regular ⟨.polynomial 47,[33, 365, 344, 21, 6, 38, 289],⟨areaIndex (0,4,7),true,(120983/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[343, 3, 364, 351, 5, 347, 27],⟨areaIndex (0,3,7),true,(90101/500000)⟩⟩, .regular ⟨.polynomial 48,[362, 25, 354, 352, 22, 346, 336],⟨areaIndex (2,4,7),true,(138831/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[343, 7, 357],⟨areaIndex (0,1,8),false,(575697/1000000)⟩⟩, .regular ⟨.polynomial 28,[2, 340, 366],⟨areaIndex (3,7,9),false,(248929/500000)⟩⟩,
   .regular ⟨.polynomial 49,[368, 367, 5],⟨areaIndex (0,8,9),true,(73709/250000)⟩⟩, .regular ⟨.polynomial 31,[9, 353, 349],⟨areaIndex (2,3,4),true,(38/125)⟩⟩,
   .regular ⟨.polynomial 32,[10, 31, 349],⟨areaIndex (2,3,7),true,(86353/250000)⟩⟩, .regular ⟨.polynomial 33,[5, 354, 30],⟨areaIndex (2,4,5),true,(391533/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(391533/1000000)⟩, ⟨areaIndex (2,3,7),true,(86353/250000)⟩, ⟨areaIndex (2,3,4),true,(38/125)⟩,
   ⟨areaIndex (0,8,9),true,(73709/250000)⟩, ⟨areaIndex (3,7,9),false,(248929/500000)⟩, ⟨areaIndex (0,1,8),false,(575697/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(138831/1000000)⟩, ⟨areaIndex (0,3,7),true,(90101/500000)⟩, ⟨areaIndex (0,4,7),true,(120983/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(27209/250000)⟩, ⟨areaIndex (0,3,5),true,(124529/1000000)⟩, ⟨areaIndex (0,2,5),true,(102463/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 35,[351, 14, 9],⟨areaIndex (3,7,9),true,(323497/1000000)⟩⟩, .regular ⟨.polynomial 38,[3],⟨areaIndex (2,4,5),false,(87/125)⟩⟩,
   .regular ⟨.polynomial 38,[2],⟨areaIndex (2,3,4),false,(608467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[352, 366, 16, 22, 14, 41, 301],⟨areaIndex (2,5,8),false,(569937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[353, 367, 17, 23, 381, 59],⟨areaIndex (3,8,9),true,(15209/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[353, 366, 13, 27, 23, 31, 361],⟨areaIndex (2,7,8),true,(4203/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[11, 29, 378, 28, 16, 371, 31],⟨areaIndex (3,5,7),true,(260423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[12, 30, 379, 29, 383, 23, 31],⟨areaIndex (4,5,7),true,(79979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[353, 7, 379, 15, 393, 64, 374],⟨areaIndex (1,2,7),true,(107043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[354, 8, 380, 16, 358, 64],⟨areaIndex (1,3,7),false,(9853/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[355, 5, 13, 23, 355],⟨areaIndex (0,3,8),false,(44319/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[1, 362, 34, 374, 376, 4],⟨areaIndex (3,5,8),true,(205773/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(205773/1000000)⟩, ⟨areaIndex (0,3,8),false,(44319/125000)⟩, ⟨areaIndex (1,3,7),false,(9853/20000)⟩,
   ⟨areaIndex (1,2,7),true,(107043/1000000)⟩, ⟨areaIndex (4,5,7),true,(79979/500000)⟩, ⟨areaIndex (3,5,7),true,(260423/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(4203/31250)⟩, ⟨areaIndex (3,8,9),true,(15209/125000)⟩, ⟨areaIndex (2,5,8),false,(569937/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(608467/1000000)⟩, ⟨areaIndex (2,4,5),false,(87/125)⟩, ⟨areaIndex (3,7,9),true,(323497/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,4,5, false⟩,[2, 363, 35, 375, 28, 365, 4],⟨areaIndex (4,5,8),true,(162043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 365, 369, 25, 4, 30, 374],⟨areaIndex (1,7,8),true,(129083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[312, 7, 369, 15, 399, 398, 397],⟨areaIndex (0,1,7),true,(31273/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[313, 8, 370, 16, 53, 380],⟨areaIndex (1,5,7),true,(139141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[20, 25, 11, 367, 23, 393],⟨areaIndex (0,3,8),true,(173679/1000000)⟩⟩, .regular ⟨.polynomial 39,[2, 389, 3],⟨areaIndex (0,1,8),true,(23653/62500)⟩⟩,
   .regular ⟨.polynomial 41,[381, 4, 369],⟨areaIndex (1,3,7),true,(315083/1000000)⟩⟩, .regular ⟨.polynomial 42,[380, 3, 11],⟨areaIndex (1,4,5),true,(392099/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 75, 397, 383, 369],⟨areaIndex (3,8,9),true,(60867/500000)⟩⟩, .regular ⟨.polynomial 10,[28, 0, 398, 372, 25],⟨areaIndex (0,3,8),true,(173701/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[78, 10, 385, 381, 365],⟨areaIndex (2,3,8),true,(118053/1000000)⟩⟩, .regular ⟨.polynomial 13,[406, 382, 33, 61, 366],⟨areaIndex (0,2,5),true,(102469/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(102469/1000000)⟩, ⟨areaIndex (2,3,8),true,(118053/1000000)⟩, ⟨areaIndex (0,3,8),true,(173701/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(60867/500000)⟩, ⟨areaIndex (1,4,5),true,(392099/1000000)⟩, ⟨areaIndex (1,3,7),true,(315083/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(23653/62500)⟩, ⟨areaIndex (0,3,8),true,(173679/1000000)⟩, ⟨areaIndex (1,5,7),true,(139141/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(31273/200000)⟩, ⟨areaIndex (1,7,8),true,(129083/1000000)⟩, ⟨areaIndex (4,5,8),true,(162043/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 45,[0, 377, 400, 383, 22],⟨areaIndex (0,3,5),true,(62273/500000)⟩⟩, .regular ⟨.polynomial 46,[397, 4, 28, 376, 14],⟨areaIndex (7,8,9),true,(109267/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[377, 2, 398, 385, 4, 381, 22],⟨areaIndex (0,3,7),true,(90219/500000)⟩⟩, .regular ⟨.polynomial 48,[396, 20, 388, 386, 18, 380, 370],⟨areaIndex (2,4,7),true,(69441/500000)⟩⟩,
   .regular ⟨.polynomial 25,[377, 6, 391],⟨areaIndex (0,1,8),false,(287717/500000)⟩⟩, .regular ⟨.polynomial 28,[2, 374, 400],⟨areaIndex (3,7,9),false,(248811/500000)⟩⟩,
   .regular ⟨.polynomial 49,[402, 401, 4],⟨areaIndex (0,8,9),true,(295267/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 25, 382],⟨areaIndex (2,3,7),true,(345549/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 387, 24],⟨areaIndex (2,4,5),true,(2449/6250)⟩⟩, .regular ⟨.polynomial 35,[384, 12, 7],⟨areaIndex (3,7,9),true,(324001/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[1],⟨areaIndex (2,3,4),false,(3801/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[384, 398, 13, 17, 11, 73, 333],⟨areaIndex (2,5,8),false,(113919/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(113919/200000)⟩, ⟨areaIndex (2,3,4),false,(3801/6250)⟩, ⟨areaIndex (3,7,9),true,(324001/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(2449/6250)⟩, ⟨areaIndex (2,3,7),true,(345549/1000000)⟩, ⟨areaIndex (0,8,9),true,(295267/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(248811/500000)⟩, ⟨areaIndex (0,1,8),false,(287717/500000)⟩, ⟨areaIndex (2,4,7),true,(69441/500000)⟩,
   ⟨areaIndex (0,3,7),true,(90219/500000)⟩, ⟨areaIndex (7,8,9),true,(109267/1000000)⟩, ⟨areaIndex (0,3,5),true,(62273/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[385, 399, 14, 18, 413, 91],⟨areaIndex (3,8,9),true,(6087/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[8, 23, 409, 22, 12, 402, 25],⟨areaIndex (3,5,7),true,(26057/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[9, 24, 410, 23, 414, 18, 25],⟨areaIndex (4,5,7),true,(1601/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[384, 5, 410, 12, 424, 95, 405],⟨areaIndex (1,2,7),true,(107047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,3, true⟩,[385, 6, 411, 13, 389, 95],⟨areaIndex (1,3,7),false,(19693/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[386, 4, 10, 19, 386],⟨areaIndex (0,3,8),false,(354053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,3,5, false⟩,[1, 393, 28, 405, 407, 4],⟨areaIndex (3,5,8),true,(205937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 395, 399, 20, 3, 24, 404],⟨areaIndex (1,7,8),true,(129109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[342, 6, 399, 12, 429, 428, 427],⟨areaIndex (0,1,7),true,(78183/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[343, 7, 400, 13, 83, 410],⟨areaIndex (1,5,7),true,(34793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[16, 20, 9, 397, 19, 423],⟨areaIndex (0,3,8),true,(173843/1000000)⟩⟩, .regular ⟨.polynomial 39,[2, 419, 3],⟨areaIndex (0,1,8),true,(15139/40000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(15139/40000)⟩, ⟨areaIndex (0,3,8),true,(173843/1000000)⟩, ⟨areaIndex (1,5,7),true,(34793/250000)⟩,
   ⟨areaIndex (0,1,7),true,(78183/500000)⟩, ⟨areaIndex (1,7,8),true,(129109/1000000)⟩, ⟨areaIndex (3,5,8),true,(205937/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(354053/1000000)⟩, ⟨areaIndex (1,3,7),false,(19693/40000)⟩, ⟨areaIndex (1,2,7),true,(107047/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(1601/10000)⟩, ⟨areaIndex (3,5,7),true,(26057/100000)⟩, ⟨areaIndex (3,8,9),true,(6087/50000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 41,[411, 4, 399],⟨areaIndex (1,3,7),true,(315109/1000000)⟩⟩, .regular ⟨.polynomial 42,[410, 3, 10],⟨areaIndex (1,4,5),true,(24517/62500)⟩⟩,
   .regular ⟨.polynomial 8,[3, 105, 427, 413, 399],⟨areaIndex (3,8,9),true,(121777/1000000)⟩⟩, .regular ⟨.polynomial 10,[24, 0, 428, 402, 21],⟨areaIndex (0,3,8),true,(173857/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[108, 9, 415, 411, 395],⟨areaIndex (2,3,8),true,(29521/250000)⟩⟩, .regular ⟨.polynomial 13,[436, 412, 28, 91, 396],⟨areaIndex (0,2,5),true,(12809/125000)⟩⟩,
   .regular ⟨.polynomial 46,[426, 3, 23, 405, 12],⟨areaIndex (7,8,9),true,(54773/500000)⟩⟩, .regular ⟨.polynomial 21,[406, 1, 427, 414, 3, 410, 19],⟨areaIndex (0,3,7),true,(180573/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 401, 427],⟨areaIndex (3,7,9),false,(497487/1000000)⟩⟩, .regular ⟨.polynomial 49,[429, 428, 2],⟨areaIndex (0,8,9),true,(147773/500000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 414, 410],⟨areaIndex (2,3,4),true,(76021/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[408, 422, 7, 11, 436, 114],⟨areaIndex (3,8,9),true,(6089/50000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(6089/50000)⟩, ⟨areaIndex (2,3,4),true,(76021/250000)⟩, ⟨areaIndex (0,8,9),true,(147773/500000)⟩,
   ⟨areaIndex (3,7,9),false,(497487/1000000)⟩, ⟨areaIndex (0,3,7),true,(180573/1000000)⟩, ⟨areaIndex (7,8,9),true,(54773/500000)⟩,
   ⟨areaIndex (0,2,5),true,(12809/125000)⟩, ⟨areaIndex (2,3,8),true,(29521/250000)⟩, ⟨areaIndex (0,3,8),true,(173857/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(121777/1000000)⟩, ⟨areaIndex (1,4,5),true,(24517/62500)⟩, ⟨areaIndex (1,3,7),true,(315109/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[3, 5, 0, 411, 4, 437],⟨areaIndex (0,3,8),true,(86969/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(86969/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(15139/40000)⟩,
   ⟨areaIndex (0,3,8),true,(86969/500000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(147773/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(315109/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(24517/62500)⟩,
   ⟨areaIndex (2,3,4),true,(76021/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩]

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
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmmpStage1
