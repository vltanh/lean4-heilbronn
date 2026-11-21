module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpmmmL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmlStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(305257/500000)), ((21139/200000),(348331/1000000)), ((638941/1000000),(881577/1000000)), ((382071/500000),(907/1000)), ((34147/250000),(25139/62500)), ((382071/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((40083/62500),(86617/100000)), ((219623/500000),(667279/1000000)), ((2779/12500),(593709/1000000)), ((99323/250000),(800143/1000000)), ((789191/1000000),(1)), ((119863/1000000),(116303/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(499767846579/1000000000000)⟩, ⟨areaIndex (4,5,9),false,(30937654781/62500000000)⟩, ⟨areaIndex (3,5,9),false,(806742237/1000000000)⟩,
   ⟨areaIndex (2,5,7),false,(653580911539/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(257641619937/500000000000)⟩, ⟨areaIndex (2,3,5),false,(940578487/1000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(435349180597/500000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(824120311361/1000000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(382071/500000)⟩,
   ⟨areaIndex (2,3,4),true,(242358380063/500000000000)⟩, ⟨areaIndex (1,5,9),true,(378631640773/1000000000000)⟩, ⟨areaIndex (1,5,7),true,(47111789/125000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(382071/500000)⟩,
   ⟨areaIndex (1,3,4),true,(602788049/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(2886425703/25000000000)⟩,
   ⟨areaIndex (1,2,5),true,(11103365331/50000000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(94594800833/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(110628684249/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(37592013781/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (499767846579/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (30937654781/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (806742237/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (653580911539/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (257641619937/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (940578487/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (435349180597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (824120311361/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (382071/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (242358380063/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (378631640773/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (47111789/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (382071/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (602788049/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (2886425703/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (11103365331/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (94594800833/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (110628684249/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37592013781/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 2 4 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 5 7 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 8 2 3 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 9 1 2 3 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 5 9 2 4 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,5,7)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (3,7,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (4,5,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (5,7,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,3,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,2,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,3,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (3,8,9) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (5,7,9) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 1 2 3 5 7 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 4 0 1 3 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (3,5,7,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,4,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   clause40_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[38, 33, 26],⟨areaIndex (1,2,4),true,(301457/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 21, 16],⟨areaIndex (3,5,7),false,(434743/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 29, 39, 32, 13],⟨areaIndex (2,4,9),true,(105351/1000000)⟩⟩, .regular ⟨.polynomial 3,[42, 30, 40, 32, 14],⟨areaIndex (2,5,9),true,(132157/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 32, 38, 34, 15],⟨areaIndex (3,4,7),true,(145731/1000000)⟩⟩, .regular ⟨.polynomial 5,[40, 33, 39, 34, 3],⟨areaIndex (1,2,3),true,(326929/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[41, 34, 40, 35, 17],⟨areaIndex (3,5,7),true,(102399/500000)⟩⟩, .regular ⟨.polynomial 6,[43, 33, 40, 37, 17],⟨areaIndex (3,4,8),true,(8147/62500)⟩⟩,
   .regular ⟨.polynomial 7,[40, 22, 39, 24, 8],⟨areaIndex (1,5,8),true,(140593/1000000)⟩⟩, .regular ⟨.polynomial 8,[38, 25, 34, 2, 12],⟨areaIndex (3,5,8),true,(137873/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[39, 24, 6, 0, 12],⟨areaIndex (2,5,8),true,(55337/500000)⟩⟩, .regular ⟨.polynomial 10,[4, 25, 33, 27, 11],⟨areaIndex (3,5,8),true,(83627/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(83627/500000)⟩, ⟨areaIndex (2,5,8),true,(55337/500000)⟩, ⟨areaIndex (3,5,8),true,(137873/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(140593/1000000)⟩, ⟨areaIndex (3,4,8),true,(8147/62500)⟩, ⟨areaIndex (3,5,7),true,(102399/500000)⟩,
   ⟨areaIndex (1,2,3),true,(326929/1000000)⟩, ⟨areaIndex (3,4,7),true,(145731/1000000)⟩, ⟨areaIndex (2,5,9),true,(132157/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(105351/1000000)⟩, ⟨areaIndex (3,5,7),false,(434743/1000000)⟩, ⟨areaIndex (1,2,4),true,(301457/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[49, 34, 43, 39, 18],⟨areaIndex (2,5,9),true,(141709/1000000)⟩⟩, .regular ⟨.polynomial 12,[30, 7, 37, 49, 10, 47, 19],⟨areaIndex (2,4,7),true,(68373/500000)⟩⟩,
   .regular ⟨.polynomial 13,[30, 11, 28, 0, 29, 40, 18],⟨areaIndex (7,8,9),true,(94049/1000000)⟩⟩, .regular ⟨.polynomial 14,[37, 41, 2, 7, 42, 34, 20],⟨areaIndex (4,8,9),true,(97453/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 31, 44, 47, 50, 3, 18],⟨areaIndex (1,2,7),true,(173047/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 31, 35, 4, 43, 32, 18],⟨areaIndex (2,7,8),true,(104733/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[60, 58, 6],⟨areaIndex (0,3,5),true,(176627/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 53, 47],⟨areaIndex (1,2,3),true,(359047/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[55, 54, 18],⟨areaIndex (1,5,7),true,(422399/1000000)⟩⟩, .regular ⟨.polynomial 20,[49, 3, 42],⟨areaIndex (2,3,8),true,(290733/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 4, 38],⟨areaIndex (2,5,7),true,(308407/1000000)⟩⟩, .regular ⟨.polynomial 22,[44, 43, 8],⟨areaIndex (3,8,9),true,(280049/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(280049/1000000)⟩, ⟨areaIndex (2,5,7),true,(308407/1000000)⟩, ⟨areaIndex (2,3,8),true,(290733/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(422399/1000000)⟩, ⟨areaIndex (1,2,3),true,(359047/1000000)⟩, ⟨areaIndex (0,3,5),true,(176627/500000)⟩,
   ⟨areaIndex (2,7,8),true,(104733/1000000)⟩, ⟨areaIndex (1,2,7),true,(173047/1000000)⟩, ⟨areaIndex (4,8,9),true,(97453/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(94049/1000000)⟩, ⟨areaIndex (2,4,7),true,(68373/500000)⟩, ⟨areaIndex (2,5,9),true,(141709/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[43, 8, 38],⟨areaIndex (4,5,9),true,(283453/1000000)⟩⟩, .regular ⟨.polynomial 24,[41, 39, 10],⟨areaIndex (5,7,9),true,(280049/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (3,4,9),false,(149171/250000)⟩⟩, .regular ⟨.polynomial 26,[50],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (1,2,5),true,(359047/1000000)⟩⟩, .regular ⟨.polynomial 28,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[42, 18, 70, 72, 76, 65],⟨areaIndex (1,3,8),true,(116461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[43, 19, 71, 73, 75, 65, 10],⟨areaIndex (1,7,8),true,(32789/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[43, 60, 66, 15, 41, 39],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[41, 25, 66, 2, 78, 14, 74],⟨areaIndex (0,5,8),true,(120797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[1, 50, 2, 25, 71, 21, 58],⟨areaIndex (2,8,9),true,(25177/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[5, 28, 12, 63, 5],⟨areaIndex (2,5,7),false,(304601/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(304601/500000)⟩, ⟨areaIndex (2,8,9),true,(25177/250000)⟩, ⟨areaIndex (0,5,8),true,(120797/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (1,7,8),true,(32789/250000)⟩, ⟨areaIndex (1,3,8),true,(116461/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(359047/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(149171/250000)⟩, ⟨areaIndex (5,7,9),true,(280049/1000000)⟩, ⟨areaIndex (4,5,9),true,(283453/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[6, 24, 25, 14, 83, 82, 81],⟨areaIndex (0,1,8),true,(104587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[41, 56, 26, 63, 61, 54, 11],⟨areaIndex (7,8,9),true,(126759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 54, 20, 27, 68, 61, 33],⟨areaIndex (3,4,8),true,(81189/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[12, 56, 59, 34, 17, 65, 4],⟨areaIndex (2,7,8),true,(125701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[12, 14, 60, 33, 86, 85, 83],⟨areaIndex (0,1,7),true,(127199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[13, 15, 61, 34, 21, 12, 78],⟨areaIndex (1,2,7),true,(13693/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[14, 16, 62, 35, 14],⟨areaIndex (3,5,7),false,(51761/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[15, 17, 63, 36, 15],⟨areaIndex (5,7,9),false,(489339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[16, 58, 20, 32, 24, 15, 81],⟨areaIndex (1,2,8),true,(13693/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[1, 7, 59, 61, 38, 67],⟨areaIndex (3,5,8),true,(85409/500000)⟩⟩,
   .regular ⟨.polynomial 29,[88, 12, 0],⟨areaIndex (0,3,5),true,(76923/200000)⟩⟩, .regular ⟨.polynomial 30,[5, 81, 75],⟨areaIndex (1,2,3),true,(12659/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(12659/31250)⟩, ⟨areaIndex (0,3,5),true,(76923/200000)⟩, ⟨areaIndex (3,5,8),true,(85409/500000)⟩,
   ⟨areaIndex (1,2,8),true,(13693/62500)⟩, ⟨areaIndex (5,7,9),false,(489339/1000000)⟩, ⟨areaIndex (3,5,7),false,(51761/125000)⟩,
   ⟨areaIndex (1,2,7),true,(13693/62500)⟩, ⟨areaIndex (0,1,7),true,(127199/1000000)⟩, ⟨areaIndex (2,7,8),true,(125701/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(81189/500000)⟩, ⟨areaIndex (7,8,9),true,(126759/1000000)⟩, ⟨areaIndex (0,1,8),true,(104587/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 0,[3, 81, 74],⟨areaIndex (1,2,4),true,(12659/31250)⟩⟩, .regular ⟨.polynomial 31,[77, 9, 70],⟨areaIndex (2,3,8),true,(311701/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[71, 70, 12],⟨areaIndex (3,8,9),true,(312759/1000000)⟩⟩, .regular ⟨.polynomial 33,[67, 65, 13],⟨areaIndex (5,7,9),true,(312759/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[23, 79, 89, 81, 63],⟨areaIndex (2,5,9),true,(150513/1000000)⟩⟩, .regular ⟨.polynomial 34,[24, 75, 88, 0, 23],⟨areaIndex (1,5,9),true,(200767/500000)⟩⟩,
   .regular ⟨.polynomial 35,[89, 68, 0, 8, 26],⟨areaIndex (1,5,8),true,(8871/50000)⟩⟩, .regular ⟨.polynomial 9,[84, 69, 2, 9, 27],⟨areaIndex (2,5,8),true,(61473/500000)⟩⟩,
   .regular ⟨.polynomial 36,[49, 93, 4, 8, 76, 27, 28],⟨areaIndex (1,2,7),true,(113787/500000)⟩⟩, .regular ⟨.polynomial 37,[103, 83, 99, 8, 20, 87, 70],⟨areaIndex (1,3,8),true,(64219/500000)⟩⟩,
   .regular ⟨.polynomial 14,[80, 84, 5, 19, 85, 77, 28],⟨areaIndex (4,8,9),true,(107641/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 93, 87],⟨areaIndex (1,2,3),true,(206787/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(206787/500000)⟩, ⟨areaIndex (4,8,9),true,(107641/1000000)⟩, ⟨areaIndex (1,3,8),true,(64219/500000)⟩,
   ⟨areaIndex (1,2,7),true,(113787/500000)⟩, ⟨areaIndex (2,5,8),true,(61473/500000)⟩, ⟨areaIndex (1,5,8),true,(8871/50000)⟩,
   ⟨areaIndex (1,5,9),true,(200767/500000)⟩, ⟨areaIndex (2,5,9),true,(150513/1000000)⟩, ⟨areaIndex (5,7,9),true,(312759/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(312759/1000000)⟩, ⟨areaIndex (2,3,8),true,(311701/1000000)⟩, ⟨areaIndex (1,2,4),true,(12659/31250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 19,[95, 94, 17],⟨areaIndex (1,5,7),true,(221527/500000)⟩⟩, .regular ⟨.polynomial 38,[33, 81, 9],⟨areaIndex (3,5,7),false,(190689/500000)⟩⟩,
   .regular ⟨.polynomial 23,[81, 3, 76],⟨areaIndex (4,5,9),true,(293641/1000000)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (3,4,9),false,(9164/15625)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (1,2,5),true,(206787/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[77, 19, 31, 107, 24, 99, 4],⟨areaIndex (1,7,8),true,(1093/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[77, 94, 100, 9, 1, 36],⟨areaIndex (2,5,7),false,(608493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[75, 28, 100, 9, 112, 20, 108],⟨areaIndex (0,5,8),true,(124147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[35, 84, 2, 13, 105, 15, 92],⟨areaIndex (2,8,9),true,(102481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[39, 23, 13, 19, 116, 115, 114],⟨areaIndex (0,1,8),true,(6617/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[74, 89, 14, 96, 94, 87, 18],⟨areaIndex (7,8,9),true,(66331/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 87, 31, 15, 101, 94, 66],⟨areaIndex (3,4,8),true,(81761/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(81761/500000)⟩, ⟨areaIndex (7,8,9),true,(66331/500000)⟩, ⟨areaIndex (0,1,8),true,(6617/62500)⟩,
   ⟨areaIndex (2,8,9),true,(102481/1000000)⟩, ⟨areaIndex (0,5,8),true,(124147/1000000)⟩, ⟨areaIndex (2,5,7),false,(608493/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(1093/8000)⟩, ⟨areaIndex (1,2,5),true,(206787/500000)⟩, ⟨areaIndex (3,4,9),false,(9164/15625)⟩,
   ⟨areaIndex (4,5,9),true,(293641/1000000)⟩, ⟨areaIndex (3,5,7),false,(190689/500000)⟩, ⟨areaIndex (1,5,7),true,(221527/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[8, 89, 92, 67, 22, 98, 3],⟨areaIndex (2,7,8),true,(65017/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[45, 21, 93, 66, 119, 118, 116],⟨areaIndex (0,1,7),true,(65573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[46, 22, 94, 67, 14, 9, 111],⟨areaIndex (1,2,7),true,(258251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[47, 89, 24, 29, 15, 10, 112],⟨areaIndex (1,2,8),true,(258251/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[118, 8, 30],⟨areaIndex (0,3,5),true,(77593/200000)⟩⟩, .regular ⟨.polynomial 30,[2, 111, 105],⟨areaIndex (1,2,3),true,(444251/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 111, 104],⟨areaIndex (1,2,4),true,(444251/1000000)⟩⟩, .regular ⟨.polynomial 31,[107, 6, 100],⟨areaIndex (2,3,8),true,(158017/500000)⟩⟩,
   .regular ⟨.polynomial 32,[101, 100, 9],⟨areaIndex (3,8,9),true,(159331/500000)⟩⟩, .regular ⟨.polynomial 33,[97, 95, 10],⟨areaIndex (5,7,9),true,(159331/500000)⟩⟩,
   .regular ⟨.polynomial 3,[17, 109, 119, 111, 93],⟨areaIndex (2,5,9),true,(7891/50000)⟩⟩, .regular ⟨.polynomial 34,[18, 105, 118, 0, 53],⟨areaIndex (1,5,9),true,(112353/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(112353/250000)⟩, ⟨areaIndex (2,5,9),true,(7891/50000)⟩, ⟨areaIndex (5,7,9),true,(159331/500000)⟩,
   ⟨areaIndex (3,8,9),true,(159331/500000)⟩, ⟨areaIndex (2,3,8),true,(158017/500000)⟩, ⟨areaIndex (1,2,4),true,(444251/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(444251/1000000)⟩, ⟨areaIndex (0,3,5),true,(77593/200000)⟩, ⟨areaIndex (1,2,8),true,(258251/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(258251/1000000)⟩, ⟨areaIndex (0,1,7),true,(65573/500000)⟩, ⟨areaIndex (2,7,8),true,(65017/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 35,[119, 98, 0, 38, 56],⟨areaIndex (1,5,8),true,(18781/100000)⟩⟩, .regular ⟨.polynomial 9,[114, 99, 2, 39, 57],⟨areaIndex (2,5,8),true,(124531/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[132, 112, 128, 7, 16, 116, 99],⟨areaIndex (1,3,8),true,(133613/1000000)⟩⟩, .regular ⟨.polynomial 14,[109, 113, 4, 15, 114, 106, 57],⟨areaIndex (4,8,9),true,(27287/250000)⟩⟩,
   .regular ⟨.polynomial 19,[123, 122, 26],⟨areaIndex (1,5,7),true,(118941/250000)⟩⟩, .regular ⟨.polynomial 38,[61, 109, 7],⟨areaIndex (3,5,7),false,(15019/40000)⟩⟩,
   .regular ⟨.polynomial 23,[109, 2, 104],⟨areaIndex (4,5,9),true,(73787/250000)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (3,4,9),false,(584989/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[14],⟨areaIndex (1,2,5),true,(444251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[105, 47, 25, 135, 19, 127, 4],⟨areaIndex (1,7,8),true,(8803/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[105, 122, 128, 19, 1, 64],⟨areaIndex (2,5,7),false,(302191/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[103, 23, 128, 8, 140, 18, 136],⟨areaIndex (0,5,8),true,(24901/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(24901/200000)⟩, ⟨areaIndex (2,5,7),false,(302191/500000)⟩, ⟨areaIndex (1,7,8),true,(8803/62500)⟩,
   ⟨areaIndex (1,2,5),true,(444251/1000000)⟩, ⟨areaIndex (3,4,9),false,(584989/1000000)⟩, ⟨areaIndex (4,5,9),true,(73787/250000)⟩,
   ⟨areaIndex (3,5,7),false,(15019/40000)⟩, ⟨areaIndex (1,5,7),true,(118941/250000)⟩, ⟨areaIndex (4,8,9),true,(27287/250000)⟩,
   ⟨areaIndex (1,3,8),true,(133613/1000000)⟩, ⟨areaIndex (2,5,8),true,(124531/1000000)⟩, ⟨areaIndex (1,5,8),true,(18781/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[63, 112, 2, 11, 133, 13, 120],⟨areaIndex (2,8,9),true,(6501/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[67, 51, 11, 17, 144, 143, 142],⟨areaIndex (0,1,8),true,(53019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[102, 117, 12, 124, 122, 115, 16],⟨areaIndex (7,8,9),true,(4179/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 115, 26, 13, 129, 122, 94],⟨areaIndex (3,4,8),true,(8207/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[8, 117, 120, 95, 20, 126, 3],⟨areaIndex (2,7,8),true,(131201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[73, 19, 121, 94, 147, 146, 144],⟨areaIndex (0,1,7),true,(65929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[74, 20, 122, 95, 24, 9, 139],⟨areaIndex (1,2,7),true,(276699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[75, 117, 22, 57, 25, 10, 140],⟨areaIndex (1,2,8),true,(276699/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[146, 8, 58],⟨areaIndex (0,3,5),true,(388323/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 139, 133],⟨areaIndex (1,2,3),true,(462699/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 139, 132],⟨areaIndex (1,2,4),true,(462699/1000000)⟩⟩, .regular ⟨.polynomial 31,[135, 6, 128],⟨areaIndex (2,3,8),true,(317201/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(317201/1000000)⟩, ⟨areaIndex (1,2,4),true,(462699/1000000)⟩, ⟨areaIndex (1,2,3),true,(462699/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(388323/1000000)⟩, ⟨areaIndex (1,2,8),true,(276699/1000000)⟩, ⟨areaIndex (1,2,7),true,(276699/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(65929/500000)⟩, ⟨areaIndex (2,7,8),true,(131201/1000000)⟩, ⟨areaIndex (3,4,8),true,(8207/50000)⟩,
   ⟨areaIndex (7,8,9),true,(4179/31250)⟩, ⟨areaIndex (0,1,8),true,(53019/500000)⟩, ⟨areaIndex (2,8,9),true,(6501/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[129, 128, 9],⟨areaIndex (3,8,9),true,(19983/62500)⟩⟩, .regular ⟨.polynomial 33,[125, 123, 10],⟨areaIndex (5,7,9),true,(19983/62500)⟩⟩,
   .regular ⟨.polynomial 3,[17, 137, 147, 139, 121],⟨areaIndex (2,5,9),true,(161931/1000000)⟩⟩, .regular ⟨.polynomial 34,[18, 133, 146, 0, 81],⟨areaIndex (1,5,9),true,(119087/250000)⟩⟩,
   .regular ⟨.polynomial 35,[147, 126, 0, 66, 84],⟨areaIndex (1,5,8),true,(24207/125000)⟩⟩, .regular ⟨.polynomial 9,[142, 127, 2, 67, 85],⟨areaIndex (2,5,8),true,(7839/62500)⟩⟩,
   .regular ⟨.polynomial 37,[160, 140, 156, 7, 16, 144, 127],⟨areaIndex (1,3,8),true,(8487/62500)⟩⟩, .regular ⟨.polynomial 14,[137, 141, 4, 15, 142, 134, 85],⟨areaIndex (4,8,9),true,(11/100)⟩⟩,
   .regular ⟨.polynomial 19,[151, 150, 26],⟨areaIndex (1,5,7),true,(481667/1000000)⟩⟩, .regular ⟨.polynomial 38,[89, 137, 7],⟨areaIndex (3,5,7),false,(374409/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[137, 2, 132],⟨areaIndex (4,5,9),true,(37/125)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (3,4,9),false,(584137/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(584137/1000000)⟩, ⟨areaIndex (4,5,9),true,(37/125)⟩, ⟨areaIndex (3,5,7),false,(374409/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(481667/1000000)⟩, ⟨areaIndex (4,8,9),true,(11/100)⟩, ⟨areaIndex (1,3,8),true,(8487/62500)⟩,
   ⟨areaIndex (2,5,8),true,(7839/62500)⟩, ⟨areaIndex (1,5,8),true,(24207/125000)⟩, ⟨areaIndex (1,5,9),true,(119087/250000)⟩,
   ⟨areaIndex (2,5,9),true,(161931/1000000)⟩, ⟨areaIndex (5,7,9),true,(19983/62500)⟩, ⟨areaIndex (3,8,9),true,(19983/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 27,[14],⟨areaIndex (1,2,5),true,(462699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[133, 75, 25, 163, 19, 155, 4],⟨areaIndex (1,7,8),true,(14161/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[133, 150, 156, 19, 1, 92],⟨areaIndex (2,5,7),false,(60191/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[131, 23, 156, 8, 168, 18, 164],⟨areaIndex (0,5,8),true,(124543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[91, 140, 2, 11, 161, 13, 148],⟨areaIndex (2,8,9),true,(52389/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[95, 79, 11, 17, 172, 171, 170],⟨areaIndex (0,1,8),true,(106131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[130, 145, 12, 152, 150, 143, 16],⟨areaIndex (7,8,9),true,(837/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 143, 26, 13, 157, 150, 122],⟨areaIndex (3,4,8),true,(164511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[8, 145, 148, 123, 20, 154, 3],⟨areaIndex (2,7,8),true,(131633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[101, 19, 149, 122, 175, 174, 172],⟨areaIndex (0,1,7),true,(65993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[102, 20, 150, 123, 24, 9, 167],⟨areaIndex (1,2,7),true,(4482/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[103, 145, 22, 85, 25, 10, 168],⟨areaIndex (1,2,8),true,(4482/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(4482/15625)⟩, ⟨areaIndex (1,2,7),true,(4482/15625)⟩, ⟨areaIndex (0,1,7),true,(65993/500000)⟩,
   ⟨areaIndex (2,7,8),true,(131633/1000000)⟩, ⟨areaIndex (3,4,8),true,(164511/1000000)⟩, ⟨areaIndex (7,8,9),true,(837/6250)⟩,
   ⟨areaIndex (0,1,8),true,(106131/1000000)⟩, ⟨areaIndex (2,8,9),true,(52389/500000)⟩, ⟨areaIndex (0,5,8),true,(124543/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(60191/100000)⟩, ⟨areaIndex (1,7,8),true,(14161/100000)⟩, ⟨areaIndex (1,2,5),true,(462699/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 29,[174, 8, 86],⟨areaIndex (0,3,5),true,(388361/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 167, 161],⟨areaIndex (1,2,3),true,(29553/62500)⟩⟩,
   .regular ⟨.polynomial 0,[2, 167, 160],⟨areaIndex (1,2,4),true,(29553/62500)⟩⟩, .regular ⟨.polynomial 31,[163, 6, 156],⟨areaIndex (2,3,8),true,(317633/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[157, 156, 9],⟨areaIndex (3,8,9),true,(3999/12500)⟩⟩, .regular ⟨.polynomial 33,[153, 151, 10],⟨areaIndex (5,7,9),true,(3999/12500)⟩⟩,
   .regular ⟨.polynomial 3,[17, 165, 175, 167, 149],⟨areaIndex (2,5,9),true,(164403/1000000)⟩⟩, .regular ⟨.polynomial 34,[18, 161, 174, 0, 109],⟨areaIndex (1,5,9),true,(492547/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[175, 154, 0, 94, 112],⟨areaIndex (1,5,8),true,(197171/1000000)⟩⟩, .regular ⟨.polynomial 9,[170, 155, 2, 95, 113],⟨areaIndex (2,5,8),true,(3149/25000)⟩⟩,
   .regular ⟨.polynomial 37,[188, 168, 184, 7, 16, 172, 155],⟨areaIndex (1,3,8),true,(4281/31250)⟩⟩, .regular ⟨.polynomial 14,[165, 169, 4, 15, 170, 162, 113],⟨areaIndex (4,8,9),true,(55257/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(55257/500000)⟩, ⟨areaIndex (1,3,8),true,(4281/31250)⟩, ⟨areaIndex (2,5,8),true,(3149/25000)⟩,
   ⟨areaIndex (1,5,8),true,(197171/1000000)⟩, ⟨areaIndex (1,5,9),true,(492547/1000000)⟩, ⟨areaIndex (2,5,9),true,(164403/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(3999/12500)⟩, ⟨areaIndex (3,8,9),true,(3999/12500)⟩, ⟨areaIndex (2,3,8),true,(317633/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(29553/62500)⟩, ⟨areaIndex (1,2,3),true,(29553/62500)⟩, ⟨areaIndex (0,3,5),true,(388361/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 19,[179, 178, 26],⟨areaIndex (1,5,7),true,(482733/1000000)⟩⟩, .regular ⟨.polynomial 38,[117, 165, 7],⟨areaIndex (3,5,7),false,(374217/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[165, 2, 160],⟨areaIndex (4,5,9),true,(148257/500000)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (3,4,9),false,(583623/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[14],⟨areaIndex (1,2,5),true,(29553/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[161, 103, 25, 191, 19, 183, 4],⟨areaIndex (1,7,8),true,(141747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[161, 178, 184, 19, 1, 120],⟨areaIndex (2,5,7),false,(12011/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[162, 179, 185, 20, 11, 12, 123],⟨areaIndex (5,7,9),false,(488141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[160, 24, 185, 9, 197, 19, 193],⟨areaIndex (0,5,8),true,(124547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[120, 169, 3, 12, 190, 14, 177],⟨areaIndex (2,8,9),true,(26303/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[124, 108, 12, 18, 201, 200, 199],⟨areaIndex (0,1,8),true,(106187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[159, 174, 13, 181, 179, 172, 17],⟨areaIndex (7,8,9),true,(26791/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(26791/200000)⟩, ⟨areaIndex (0,1,8),true,(106187/1000000)⟩, ⟨areaIndex (2,8,9),true,(26303/250000)⟩,
   ⟨areaIndex (0,5,8),true,(124547/1000000)⟩, ⟨areaIndex (5,7,9),false,(488141/1000000)⟩, ⟨areaIndex (2,5,7),false,(12011/20000)⟩,
   ⟨areaIndex (1,7,8),true,(141747/1000000)⟩, ⟨areaIndex (1,2,5),true,(29553/62500)⟩, ⟨areaIndex (3,4,9),false,(583623/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(148257/500000)⟩, ⟨areaIndex (3,5,7),false,(374217/1000000)⟩, ⟨areaIndex (1,5,7),true,(482733/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 172, 27, 14, 186, 179, 151],⟨areaIndex (3,4,8),true,(2059/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[9, 174, 177, 152, 21, 183, 3],⟨areaIndex (2,7,8),true,(32961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[130, 20, 178, 151, 204, 203, 201],⟨areaIndex (0,1,7),true,(13201/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[131, 21, 179, 152, 25, 10, 196],⟨areaIndex (1,2,7),true,(146131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[132, 174, 23, 114, 26, 11, 197],⟨areaIndex (1,2,8),true,(146131/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 5, 175, 177, 154, 183],⟨areaIndex (3,5,8),true,(171237/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[204, 9, 0],⟨areaIndex (0,3,5),true,(24299/62500)⟩⟩, .regular ⟨.polynomial 30,[3, 197, 191],⟨areaIndex (1,2,3),true,(239131/500000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 197, 190],⟨areaIndex (1,2,4),true,(239131/500000)⟩⟩, .regular ⟨.polynomial 31,[193, 7, 186],⟨areaIndex (2,3,8),true,(79461/250000)⟩⟩,
   .regular ⟨.polynomial 32,[187, 186, 10],⟨areaIndex (3,8,9),true,(63991/200000)⟩⟩, .regular ⟨.polynomial 33,[183, 181, 11],⟨areaIndex (5,7,9),true,(63991/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(63991/200000)⟩, ⟨areaIndex (3,8,9),true,(63991/200000)⟩, ⟨areaIndex (2,3,8),true,(79461/250000)⟩,
   ⟨areaIndex (1,2,4),true,(239131/500000)⟩, ⟨areaIndex (1,2,3),true,(239131/500000)⟩, ⟨areaIndex (0,3,5),true,(24299/62500)⟩,
   ⟨areaIndex (3,5,8),true,(171237/1000000)⟩, ⟨areaIndex (1,2,8),true,(146131/500000)⟩, ⟨areaIndex (1,2,7),true,(146131/500000)⟩,
   ⟨areaIndex (0,1,7),true,(13201/100000)⟩, ⟨areaIndex (2,7,8),true,(32961/250000)⟩, ⟨areaIndex (3,4,8),true,(2059/12500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 3,[19, 195, 205, 197, 179],⟨areaIndex (2,5,9),true,(165763/1000000)⟩⟩, .regular ⟨.polynomial 34,[20, 191, 204, 0, 139],⟨areaIndex (1,5,9),true,(250729/500000)⟩⟩,
   .regular ⟨.polynomial 35,[205, 184, 0, 8, 142],⟨areaIndex (1,5,8),true,(49843/250000)⟩⟩, .regular ⟨.polynomial 9,[200, 185, 2, 9, 143],⟨areaIndex (2,5,8),true,(126343/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[218, 198, 214, 7, 17, 202, 185],⟨areaIndex (1,3,8),true,(34409/250000)⟩⟩, .regular ⟨.polynomial 14,[195, 199, 4, 16, 200, 192, 143],⟨areaIndex (4,8,9),true,(110799/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[209, 208, 28],⟨areaIndex (1,5,7),true,(19317/40000)⟩⟩, .regular ⟨.polynomial 38,[147, 195, 7],⟨areaIndex (3,5,7),false,(187091/500000)⟩⟩,
   .regular ⟨.polynomial 23,[195, 2, 190],⟨areaIndex (4,5,9),true,(296799/1000000)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (3,4,9),false,(291669/500000)⟩⟩,
   .regular ⟨.polynomial 27,[14],⟨areaIndex (1,2,5),true,(239131/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[191, 17, 26, 221, 20, 213, 4],⟨areaIndex (1,7,8),true,(141791/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(141791/1000000)⟩, ⟨areaIndex (1,2,5),true,(239131/500000)⟩, ⟨areaIndex (3,4,9),false,(291669/500000)⟩,
   ⟨areaIndex (4,5,9),true,(296799/1000000)⟩, ⟨areaIndex (3,5,7),false,(187091/500000)⟩, ⟨areaIndex (1,5,7),true,(19317/40000)⟩,
   ⟨areaIndex (4,8,9),true,(110799/1000000)⟩, ⟨areaIndex (1,3,8),true,(34409/250000)⟩, ⟨areaIndex (2,5,8),true,(126343/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(49843/250000)⟩, ⟨areaIndex (1,5,9),true,(250729/500000)⟩, ⟨areaIndex (2,5,9),true,(165763/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[191, 208, 214, 20, 1, 150],⟨areaIndex (2,5,7),false,(37489/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[192, 209, 215, 21, 11, 12, 153],⟨areaIndex (5,7,9),false,(121691/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[190, 25, 215, 9, 227, 19, 223],⟨areaIndex (0,5,8),true,(7787/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[150, 199, 3, 12, 220, 14, 207],⟨areaIndex (2,8,9),true,(13181/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[154, 22, 12, 18, 231, 230, 229],⟨areaIndex (0,1,8),true,(106227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[189, 204, 13, 211, 209, 202, 17],⟨areaIndex (7,8,9),true,(133961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 202, 28, 14, 216, 209, 181],⟨areaIndex (3,4,8),true,(4121/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[9, 204, 207, 182, 21, 213, 3],⟨areaIndex (2,7,8),true,(32989/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[160, 20, 208, 181, 234, 233, 231],⟨areaIndex (0,1,7),true,(66007/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[161, 21, 209, 182, 25, 10, 226],⟨areaIndex (1,2,7),true,(295119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[162, 204, 23, 28, 26, 11, 227],⟨areaIndex (1,2,8),true,(295119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 5, 205, 207, 184, 213],⟨areaIndex (3,5,8),true,(85861/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(85861/500000)⟩, ⟨areaIndex (1,2,8),true,(295119/1000000)⟩, ⟨areaIndex (1,2,7),true,(295119/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(66007/500000)⟩, ⟨areaIndex (2,7,8),true,(32989/250000)⟩, ⟨areaIndex (3,4,8),true,(4121/25000)⟩,
   ⟨areaIndex (7,8,9),true,(133961/1000000)⟩, ⟨areaIndex (0,1,8),true,(106227/1000000)⟩, ⟨areaIndex (2,8,9),true,(13181/125000)⟩,
   ⟨areaIndex (0,5,8),true,(7787/62500)⟩, ⟨areaIndex (5,7,9),false,(121691/250000)⟩, ⟨areaIndex (2,5,7),false,(37489/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 29,[234, 9, 0],⟨areaIndex (0,3,5),true,(194657/500000)⟩⟩, .regular ⟨.polynomial 30,[3, 227, 221],⟨areaIndex (1,2,3),true,(481119/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 227, 220],⟨areaIndex (1,2,4),true,(481119/1000000)⟩⟩, .regular ⟨.polynomial 31,[223, 7, 216],⟨areaIndex (2,3,8),true,(79489/250000)⟩⟩,
   .regular ⟨.polynomial 32,[217, 216, 10],⟨areaIndex (3,8,9),true,(319961/1000000)⟩⟩, .regular ⟨.polynomial 33,[213, 211, 11],⟨areaIndex (5,7,9),true,(319961/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[19, 225, 235, 227, 209],⟨areaIndex (2,5,9),true,(166489/1000000)⟩⟩, .regular ⟨.polynomial 34,[20, 221, 234, 0, 169],⟨areaIndex (1,5,9),true,(126553/250000)⟩⟩,
   .regular ⟨.polynomial 35,[235, 214, 0, 8, 172],⟨areaIndex (1,5,8),true,(100359/500000)⟩⟩, .regular ⟨.polynomial 9,[230, 215, 2, 9, 173],⟨areaIndex (2,5,8),true,(31651/250000)⟩⟩,
   .regular ⟨.polynomial 37,[248, 228, 244, 7, 17, 232, 215],⟨areaIndex (1,3,8),true,(68991/500000)⟩⟩, .regular ⟨.polynomial 14,[225, 229, 4, 16, 230, 222, 173],⟨areaIndex (4,8,9),true,(110953/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(110953/1000000)⟩, ⟨areaIndex (1,3,8),true,(68991/500000)⟩, ⟨areaIndex (2,5,8),true,(31651/250000)⟩,
   ⟨areaIndex (1,5,8),true,(100359/500000)⟩, ⟨areaIndex (1,5,9),true,(126553/250000)⟩, ⟨areaIndex (2,5,9),true,(166489/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(319961/1000000)⟩, ⟨areaIndex (3,8,9),true,(319961/1000000)⟩, ⟨areaIndex (2,3,8),true,(79489/250000)⟩,
   ⟨areaIndex (1,2,4),true,(481119/1000000)⟩, ⟨areaIndex (1,2,3),true,(481119/1000000)⟩, ⟨areaIndex (0,3,5),true,(194657/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 19,[239, 238, 28],⟨areaIndex (1,5,7),true,(6037/12500)⟩⟩, .regular ⟨.polynomial 38,[177, 225, 7],⟨areaIndex (3,5,7),false,(11693/31250)⟩⟩,
   .regular ⟨.polynomial 23,[225, 2, 220],⟨areaIndex (4,5,9),true,(296953/1000000)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (3,4,9),false,(36449/62500)⟩⟩,
   .regular ⟨.polynomial 27,[14],⟨areaIndex (1,2,5),true,(481119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[221, 17, 26, 251, 20, 243, 4],⟨areaIndex (1,7,8),true,(141817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[221, 238, 244, 20, 1, 180],⟨areaIndex (2,5,7),false,(599441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[222, 239, 245, 21, 11, 12, 183],⟨areaIndex (5,7,9),false,(48603/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[220, 25, 245, 9, 257, 19, 253],⟨areaIndex (0,5,8),true,(124649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[180, 229, 3, 12, 250, 14, 237],⟨areaIndex (2,8,9),true,(4223/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[184, 22, 12, 18, 261, 260, 259],⟨areaIndex (0,1,8),true,(21251/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[219, 234, 13, 241, 239, 232, 17],⟨areaIndex (7,8,9),true,(66981/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(66981/500000)⟩, ⟨areaIndex (0,1,8),true,(21251/200000)⟩, ⟨areaIndex (2,8,9),true,(4223/40000)⟩,
   ⟨areaIndex (0,5,8),true,(124649/1000000)⟩, ⟨areaIndex (5,7,9),false,(48603/100000)⟩, ⟨areaIndex (2,5,7),false,(599441/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(141817/1000000)⟩, ⟨areaIndex (1,2,5),true,(481119/1000000)⟩, ⟨areaIndex (3,4,9),false,(36449/62500)⟩,
   ⟨areaIndex (4,5,9),true,(296953/1000000)⟩, ⟨areaIndex (3,5,7),false,(11693/31250)⟩, ⟨areaIndex (1,5,7),true,(6037/12500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 232, 28, 14, 246, 239, 211],⟨areaIndex (3,4,8),true,(164909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[9, 234, 237, 212, 21, 243, 3],⟨areaIndex (2,7,8),true,(26403/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[190, 20, 238, 211, 24, 9, 255],⟨areaIndex (1,2,7),true,(296621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[191, 233, 22, 27, 25, 10, 256],⟨areaIndex (1,2,8),true,(296621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 4, 234, 236, 213, 242],⟨areaIndex (3,5,8),true,(171981/1000000)⟩⟩, .regular ⟨.polynomial 29,[263, 8, 0],⟨areaIndex (0,3,5),true,(38963/100000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 256, 250],⟨areaIndex (1,2,3),true,(482621/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 256, 249],⟨areaIndex (1,2,4),true,(482621/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[252, 6, 245],⟨areaIndex (2,3,8),true,(63603/200000)⟩⟩, .regular ⟨.polynomial 32,[246, 245, 9],⟨areaIndex (3,8,9),true,(159981/500000)⟩⟩,
   .regular ⟨.polynomial 33,[242, 240, 10],⟨areaIndex (5,7,9),true,(159981/500000)⟩⟩, .regular ⟨.polynomial 3,[18, 254, 264, 256, 238],⟨areaIndex (2,5,9),true,(20859/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(20859/125000)⟩, ⟨areaIndex (5,7,9),true,(159981/500000)⟩, ⟨areaIndex (3,8,9),true,(159981/500000)⟩,
   ⟨areaIndex (2,3,8),true,(63603/200000)⟩, ⟨areaIndex (1,2,4),true,(482621/1000000)⟩, ⟨areaIndex (1,2,3),true,(482621/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(38963/100000)⟩, ⟨areaIndex (3,5,8),true,(171981/1000000)⟩, ⟨areaIndex (1,2,8),true,(296621/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(296621/1000000)⟩, ⟨areaIndex (2,7,8),true,(26403/200000)⟩, ⟨areaIndex (3,4,8),true,(164909/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 34,[19, 250, 263, 0, 198],⟨areaIndex (1,5,9),true,(508721/1000000)⟩⟩, .regular ⟨.polynomial 35,[264, 243, 0, 8, 201],⟨areaIndex (1,5,8),true,(201433/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[259, 244, 2, 9, 202],⟨areaIndex (2,5,8),true,(63371/500000)⟩⟩, .regular ⟨.polynomial 37,[277, 257, 273, 7, 16, 261, 244],⟨areaIndex (1,3,8),true,(17271/125000)⟩⟩,
   .regular ⟨.polynomial 14,[254, 258, 4, 15, 259, 251, 202],⟨areaIndex (4,8,9),true,(27759/250000)⟩⟩, .regular ⟨.polynomial 19,[268, 267, 27],⟨areaIndex (1,5,7),true,(241483/500000)⟩⟩,
   .regular ⟨.polynomial 38,[206, 254, 7],⟨areaIndex (3,5,7),false,(14967/40000)⟩⟩, .regular ⟨.polynomial 23,[254, 2, 249],⟨areaIndex (4,5,9),true,(74259/250000)⟩⟩,
   .regular ⟨.polynomial 25,[0],⟨areaIndex (3,4,9),false,(583101/1000000)⟩⟩, .regular ⟨.polynomial 27,[14],⟨areaIndex (1,2,5),true,(482621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[250, 17, 25, 280, 49, 272, 4],⟨areaIndex (1,7,8),true,(141829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[250, 267, 273, 20, 1, 209],⟨areaIndex (2,5,7),false,(14981/25000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(14981/25000)⟩, ⟨areaIndex (1,7,8),true,(141829/1000000)⟩, ⟨areaIndex (1,2,5),true,(482621/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(583101/1000000)⟩, ⟨areaIndex (4,5,9),true,(74259/250000)⟩, ⟨areaIndex (3,5,7),false,(14967/40000)⟩,
   ⟨areaIndex (1,5,7),true,(241483/500000)⟩, ⟨areaIndex (4,8,9),true,(27759/250000)⟩, ⟨areaIndex (1,3,8),true,(17271/125000)⟩,
   ⟨areaIndex (2,5,8),true,(63371/500000)⟩, ⟨areaIndex (1,5,8),true,(201433/1000000)⟩, ⟨areaIndex (1,5,9),true,(508721/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[251, 268, 274, 21, 11, 12, 212],⟨areaIndex (5,7,9),false,(242821/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[249, 24, 274, 9, 286, 19, 282],⟨areaIndex (0,5,8),true,(124683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[209, 258, 3, 12, 279, 14, 266],⟨areaIndex (2,8,9),true,(105641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[213, 22, 12, 18, 290, 289, 288],⟨areaIndex (0,1,8),true,(106269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 260, 26, 13, 274, 267, 239],⟨areaIndex (3,4,8),true,(32989/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[8, 262, 265, 240, 20, 271, 2],⟨areaIndex (2,7,8),true,(132047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[218, 19, 266, 239, 292, 291, 289],⟨areaIndex (0,1,7),true,(26403/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[219, 20, 267, 240, 24, 9, 284],⟨areaIndex (1,2,7),true,(297409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[220, 262, 22, 27, 25, 10, 285],⟨areaIndex (1,2,8),true,(297409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 33, 263, 265, 242, 271],⟨areaIndex (3,5,8),true,(86059/500000)⟩⟩,
   .regular ⟨.polynomial 29,[292, 8, 0],⟨areaIndex (0,3,5),true,(389801/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 285, 279],⟨areaIndex (1,2,3),true,(483409/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(483409/1000000)⟩, ⟨areaIndex (0,3,5),true,(389801/1000000)⟩, ⟨areaIndex (3,5,8),true,(86059/500000)⟩,
   ⟨areaIndex (1,2,8),true,(297409/1000000)⟩, ⟨areaIndex (1,2,7),true,(297409/1000000)⟩, ⟨areaIndex (0,1,7),true,(26403/200000)⟩,
   ⟨areaIndex (2,7,8),true,(132047/1000000)⟩, ⟨areaIndex (3,4,8),true,(32989/200000)⟩, ⟨areaIndex (0,1,8),true,(106269/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(105641/1000000)⟩, ⟨areaIndex (0,5,8),true,(124683/1000000)⟩, ⟨areaIndex (5,7,9),false,(242821/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 0,[3, 285, 278],⟨areaIndex (1,2,4),true,(483409/1000000)⟩⟩, .regular ⟨.polynomial 31,[281, 7, 274],⟨areaIndex (2,3,8),true,(318047/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[16, 281, 291, 283, 265],⟨areaIndex (2,5,9),true,(167073/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 277, 290, 0, 225],⟨areaIndex (1,5,9),true,(12751/25000)⟩⟩,
   .regular ⟨.polynomial 35,[291, 270, 0, 6, 228],⟨areaIndex (1,5,8),true,(20181/100000)⟩⟩, .regular ⟨.polynomial 37,[303, 283, 299, 4, 13, 287, 270],⟨areaIndex (1,3,8),true,(27653/200000)⟩⟩,
   .regular ⟨.polynomial 14,[280, 284, 3, 13, 285, 277, 228],⟨areaIndex (4,8,9),true,(111079/1000000)⟩⟩, .regular ⟨.polynomial 19,[294, 293, 24],⟨areaIndex (1,5,7),true,(482967/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[279, 1, 274],⟨areaIndex (4,5,9),true,(297079/1000000)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (3,4,9),false,(291529/500000)⟩⟩,
   .regular ⟨.polynomial 27,[10],⟨areaIndex (1,2,5),true,(483409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[275, 13, 21, 305, 16, 297, 3],⟨areaIndex (1,7,8),true,(28367/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(28367/200000)⟩, ⟨areaIndex (1,2,5),true,(483409/1000000)⟩, ⟨areaIndex (3,4,9),false,(291529/500000)⟩,
   ⟨areaIndex (4,5,9),true,(297079/1000000)⟩, ⟨areaIndex (1,5,7),true,(482967/1000000)⟩, ⟨areaIndex (4,8,9),true,(111079/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(27653/200000)⟩, ⟨areaIndex (1,5,8),true,(20181/100000)⟩, ⟨areaIndex (1,5,9),true,(12751/25000)⟩,
   ⟨areaIndex (2,5,9),true,(167073/1000000)⟩, ⟨areaIndex (2,3,8),true,(318047/1000000)⟩, ⟨areaIndex (1,2,4),true,(483409/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[275, 292, 298, 16, 8, 9, 236],⟨areaIndex (5,7,9),false,(485439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[273, 20, 298, 7, 310, 14, 306],⟨areaIndex (0,5,8),true,(124701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[233, 282, 2, 9, 303, 11, 290],⟨areaIndex (2,8,9),true,(26419/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[5, 284, 287, 262, 13, 293, 0],⟨areaIndex (2,7,8),true,(4127/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[240, 41, 288, 261, 16, 5, 305],⟨areaIndex (1,2,7),true,(297823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[4, 53, 283, 285, 262, 291],⟨areaIndex (3,5,8),true,(17219/100000)⟩⟩,
   .regular ⟨.polynomial 29,[312, 4, 0],⟨areaIndex (0,3,5),true,(389891/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 305, 299],⟨areaIndex (1,2,3),true,(483823/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 299, 309, 301, 283],⟨areaIndex (2,5,9),true,(167179/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 295, 308, 0, 243],⟨areaIndex (1,5,9),true,(127683/250000)⟩⟩,
   .regular ⟨.polynomial 35,[309, 288, 0, 4, 246],⟨areaIndex (1,5,8),true,(25251/125000)⟩⟩, .regular ⟨.polynomial 9,[304, 289, 2, 5, 247],⟨areaIndex (2,5,8),true,(63427/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(63427/500000)⟩, ⟨areaIndex (1,5,8),true,(25251/125000)⟩, ⟨areaIndex (1,5,9),true,(127683/250000)⟩,
   ⟨areaIndex (2,5,9),true,(167179/1000000)⟩, ⟨areaIndex (1,2,3),true,(483823/1000000)⟩, ⟨areaIndex (0,3,5),true,(389891/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(17219/100000)⟩, ⟨areaIndex (1,2,7),true,(297823/1000000)⟩, ⟨areaIndex (2,7,8),true,(4127/31250)⟩,
   ⟨areaIndex (2,8,9),true,(26419/250000)⟩, ⟨areaIndex (0,5,8),true,(124701/1000000)⟩, ⟨areaIndex (5,7,9),false,(485439/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 39,[302, 0, 295],⟨areaIndex (2,4,5),true,(156427/500000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(483823/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[1],⟨areaIndex (2,3,4),false,(343573/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[290, 307, 313, 10, 1, 249],⟨areaIndex (2,5,7),false,(599079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 296, 12, 4, 310, 303, 275],⟨areaIndex (3,4,8),true,(6599/40000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(6599/40000)⟩, ⟨areaIndex (2,5,7),false,(599079/1000000)⟩, ⟨areaIndex (2,3,4),false,(343573/500000)⟩,
   ⟨areaIndex (1,2,5),true,(483823/1000000)⟩, ⟨areaIndex (2,4,5),true,(156427/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(389891/1000000)⟩, ⟨areaIndex (1,2,3),true,(483823/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(25251/125000)⟩, ⟨areaIndex (2,3,4),false,(343573/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(6599/40000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,8,9),true,(159981/500000)⟩,
   ⟨areaIndex (5,7,9),true,(159981/500000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmlStage1
