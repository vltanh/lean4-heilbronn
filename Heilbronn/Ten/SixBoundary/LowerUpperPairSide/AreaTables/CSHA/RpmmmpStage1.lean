module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rpmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RpmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121299/1000000),(141009/500000)), ((52917/500000),(135691/250000)), ((1089/2500),(34011/40000)), ((5633/12500),(907/1000)), ((30447/200000),(290829/500000)), ((818399/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((19623/50000),(847411/1000000)), ((5368/15625),(91077/125000)), ((164019/1000000),(158621/250000)), ((229901/500000),(396321/500000)), ((204347/250000),(1)), ((3719/12500),(46389/62500))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(40558817559/62500000000)⟩, ⟨areaIndex (2,5,9),false,(138705121/156250000)⟩, ⟨areaIndex (2,4,9),false,(9684003797/12500000000)⟩,
   ⟨areaIndex (2,3,5),false,(2398723/2500000)⟩, ⟨areaIndex (2,3,4),false,(164282411/200000000)⟩, ⟨areaIndex (0,8,9),false,(642439407801/1000000000000)⟩,
   ⟨areaIndex (0,5,9),false,(878701/1000000)⟩, ⟨areaIndex (0,4,9),false,(170374799213/200000000000)⟩, ⟨areaIndex (0,3,8),false,(617324818521/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,3,4),false,(165712754573/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(43977553653/250000000000)⟩, ⟨areaIndex (0,2,7),true,(3437124867/25000000000)⟩, ⟨areaIndex (0,2,5),true,(584118909/2500000000)⟩,
   ⟨areaIndex (0,2,4),true,(35568596943/100000000000)⟩, ⟨areaIndex (0,2,3),true,(661899849/2500000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (40558817559/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (138705121/156250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (9684003797/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (2398723/2500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (164282411/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (642439407801/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (170374799213/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (617324818521/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (165712754573/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (43977553653/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (3437124867/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (584118909/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (35568596943/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (661899849/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 3 4 5 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 3 4 7 8 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 5 7 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 4 3 5 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 4 5 7 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 5 0 3 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 5 7 0 3 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 5 7 0 4 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 9 0 2 3 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 8 0 3 4 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 8 0 3 4 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 0 4 5 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 8 9 0 3 4 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 8 9 2 3 5 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,4,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,5,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,7,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,3,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,8,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 0 4 3 5 7 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 4 0 3 7 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,5,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,5,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,7,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def terms44 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation45 : Relation := .fan (0,4,9) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 3 7 0 2 5 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,3,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 42, 23],⟨areaIndex (0,4,7),false,(160641/250000)⟩⟩, .regular ⟨.polynomial 1,[10, 43, 22],⟨areaIndex (0,5,7),false,(692701/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 40, 43, 42, 12],⟨areaIndex (0,5,8),true,(109211/1000000)⟩⟩, .regular ⟨.polynomial 3,[52, 25, 47, 35, 7],⟨areaIndex (0,3,9),true,(2171/20000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 16, 40, 17, 2],⟨areaIndex (5,8,9),true,(26959/250000)⟩⟩, .regular ⟨.polynomial 5,[36, 25, 31, 29, 8],⟨areaIndex (4,5,9),true,(94309/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 0, 32, 28, 8],⟨areaIndex (3,5,9),true,(94631/1000000)⟩⟩, .regular ⟨.polynomial 7,[22, 3, 2, 51, 1, 48, 16],⟨areaIndex (4,8,9),true,(63301/500000)⟩⟩,
   .regular ⟨.polynomial 8,[22, 4, 19, 52, 0, 50, 16],⟨areaIndex (4,7,9),true,(17497/125000)⟩⟩, .regular ⟨.polynomial 9,[22, 5, 20, 52, 4, 51, 17],⟨areaIndex (5,7,9),true,(137149/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 54, 28, 50, 3, 49, 17],⟨areaIndex (3,5,7),true,(152877/1000000)⟩⟩, .regular ⟨.polynomial 11,[24, 48, 22, 51, 1, 49, 10],⟨areaIndex (5,8,9),true,(66877/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(66877/500000)⟩, ⟨areaIndex (3,5,7),true,(152877/1000000)⟩, ⟨areaIndex (5,7,9),true,(137149/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(17497/125000)⟩, ⟨areaIndex (4,8,9),true,(63301/500000)⟩, ⟨areaIndex (3,5,9),true,(94631/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(94309/1000000)⟩, ⟨areaIndex (5,8,9),true,(26959/250000)⟩, ⟨areaIndex (0,3,9),true,(2171/20000)⟩,
   ⟨areaIndex (0,5,8),true,(109211/1000000)⟩, ⟨areaIndex (0,5,7),false,(692701/1000000)⟩, ⟨areaIndex (0,4,7),false,(160641/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 38, 30, 59, 8, 40, 15],⟨areaIndex (0,7,9),true,(121477/1000000)⟩⟩, .regular ⟨.polynomial 13,[57, 26, 51, 2, 54, 29, 11],⟨areaIndex (3,4,8),true,(37789/250000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 4, 48, 30, 51, 27, 12],⟨areaIndex (4,8,9),true,(29809/200000)⟩⟩, .regular ⟨.polynomial 15,[64, 5, 57, 41, 61, 8, 21],⟨areaIndex (2,3,7),true,(64791/500000)⟩⟩,
   .regular ⟨.polynomial 16,[60, 29, 40, 51, 56, 35, 25],⟨areaIndex (4,7,8),true,(93137/1000000)⟩⟩, .regular ⟨.polynomial 17,[61, 28, 39, 52, 13, 0, 24],⟨areaIndex (3,7,8),true,(19557/200000)⟩⟩,
   .regular ⟨.polynomial 18,[58, 29, 12, 53, 55, 31, 24],⟨areaIndex (4,7,8),true,(23319/250000)⟩⟩, .regular ⟨.polynomial 19,[63, 30, 58, 36, 61, 4, 24],⟨areaIndex (3,4,7),true,(40607/250000)⟩⟩,
   .regular ⟨.polynomial 20,[53, 31, 48, 37, 4, 8, 20],⟨areaIndex (3,5,7),true,(166149/1000000)⟩⟩, .regular ⟨.polynomial 21,[30, 63, 0],⟨areaIndex (0,5,7),false,(19361/31250)⟩⟩,
   .regular ⟨.polynomial 22,[64, 57, 4],⟨areaIndex (0,3,8),true,(56757/200000)⟩⟩, .regular ⟨.polynomial 23,[61, 30, 8],⟨areaIndex (0,8,9),false,(609829/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(609829/1000000)⟩, ⟨areaIndex (0,3,8),true,(56757/200000)⟩, ⟨areaIndex (0,5,7),false,(19361/31250)⟩,
   ⟨areaIndex (3,5,7),true,(166149/1000000)⟩, ⟨areaIndex (3,4,7),true,(40607/250000)⟩, ⟨areaIndex (4,7,8),true,(23319/250000)⟩,
   ⟨areaIndex (3,7,8),true,(19557/200000)⟩, ⟨areaIndex (4,7,8),true,(93137/1000000)⟩, ⟨areaIndex (2,3,7),true,(64791/500000)⟩,
   ⟨areaIndex (4,8,9),true,(29809/200000)⟩, ⟨areaIndex (3,4,8),true,(37789/250000)⟩, ⟨areaIndex (0,7,9),true,(121477/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[21, 59, 37],⟨areaIndex (0,5,7),true,(295211/1000000)⟩⟩, .regular ⟨.polynomial 25,[60, 12, 36],⟨areaIndex (0,8,9),true,(307477/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[58],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,5, true⟩,[38, 14, 66, 5, 71, 68],⟨areaIndex (0,5,8),true,(27437/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[38, 8, 4, 71, 74, 61, 55],⟨areaIndex (2,7,9),true,(34457/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[37, 15, 4, 68, 36, 24],⟨areaIndex (5,8,9),false,(431573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[9, 44, 66, 2, 75, 55, 11],⟨areaIndex (3,4,8),true,(195513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[10, 45, 67, 3, 75, 11],⟨areaIndex (3,5,8),true,(133607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[11, 46, 68, 4, 70, 27, 24],⟨areaIndex (4,8,9),true,(192417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[10, 45, 21, 69, 78, 2, 56],⟨areaIndex (3,4,7),true,(205073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[11, 46, 22, 70, 78, 2, 28],⟨areaIndex (3,5,7),true,(193799/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(193799/1000000)⟩, ⟨areaIndex (3,4,7),true,(205073/1000000)⟩, ⟨areaIndex (4,8,9),true,(192417/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(133607/1000000)⟩, ⟨areaIndex (3,4,8),true,(195513/1000000)⟩, ⟨areaIndex (5,8,9),false,(431573/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(34457/200000)⟩, ⟨areaIndex (0,5,8),true,(27437/250000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,8,9),true,(307477/1000000)⟩, ⟨areaIndex (0,5,7),true,(295211/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[36, 47, 6, 61, 67, 51, 30],⟨areaIndex (4,5,7),true,(119843/1000000)⟩⟩, .regular ⟨.polynomial 28,[19, 18],⟨areaIndex (0,3,4),true,(697911/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 51],⟨areaIndex (0,3,5),true,(139527/200000)⟩⟩, .regular ⟨.polynomial 30,[21, 52],⟨areaIndex (2,3,5),true,(139527/200000)⟩⟩,
   .regular ⟨.polynomial 0,[50, 82, 5],⟨areaIndex (0,4,7),false,(530491/1000000)⟩⟩, .regular ⟨.polynomial 31,[51, 79, 9],⟨areaIndex (0,3,8),false,(540051/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[51, 84, 6],⟨areaIndex (0,5,7),false,(295951/500000)⟩⟩, .regular ⟨.polynomial 32,[68, 13, 54],⟨areaIndex (2,8,9),true,(71657/200000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 82, 21, 84, 54],⟨areaIndex (0,5,8),true,(27539/250000)⟩⟩, .regular ⟨.polynomial 3,[94, 67, 7, 77, 17],⟨areaIndex (0,3,9),true,(31043/250000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 68, 78, 70, 18],⟨areaIndex (3,5,9),true,(50991/500000)⟩⟩, .regular ⟨.polynomial 4,[2, 37, 83, 60, 4],⟨areaIndex (5,8,9),true,(26913/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(26913/200000)⟩, ⟨areaIndex (3,5,9),true,(50991/500000)⟩, ⟨areaIndex (0,3,9),true,(31043/250000)⟩,
   ⟨areaIndex (0,5,8),true,(27539/250000)⟩, ⟨areaIndex (2,8,9),true,(71657/200000)⟩, ⟨areaIndex (0,5,7),false,(295951/500000)⟩,
   ⟨areaIndex (0,3,8),false,(540051/1000000)⟩, ⟨areaIndex (0,4,7),false,(530491/1000000)⟩, ⟨areaIndex (2,3,5),true,(139527/200000)⟩,
   ⟨areaIndex (0,3,5),true,(139527/200000)⟩, ⟨areaIndex (0,3,4),true,(697911/1000000)⟩, ⟨areaIndex (4,5,7),true,(119843/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 5,[79, 1, 74, 72, 21],⟨areaIndex (4,5,9),true,(10253/100000)⟩⟩, .regular ⟨.polynomial 34,[76, 60, 5, 62, 18],⟨areaIndex (2,7,8),true,(97247/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 4, 61, 12, 16, 92, 8],⟨areaIndex (4,7,9),true,(87383/500000)⟩⟩, .regular ⟨.polynomial 9,[64, 5, 62, 12, 3, 93, 9],⟨areaIndex (5,7,9),true,(41173/250000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 90, 65, 14, 34, 92, 11],⟨areaIndex (3,5,8),true,(173467/1000000)⟩⟩, .regular ⟨.polynomial 11,[66, 90, 64, 93, 1, 91, 12],⟨areaIndex (5,8,9),true,(4171/25000)⟩⟩,
   .regular ⟨.polynomial 36,[96, 83, 36, 102, 31, 84, 26],⟨areaIndex (0,7,8),true,(2421/25000)⟩⟩, .regular ⟨.polynomial 12,[97, 81, 73, 102, 9, 83, 28],⟨areaIndex (0,7,9),true,(133313/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[94, 4, 30, 19, 93, 69, 13],⟨areaIndex (4,8,9),true,(197173/1000000)⟩⟩, .regular ⟨.polynomial 15,[106, 5, 99, 83, 103, 10, 63],⟨areaIndex (2,3,7),true,(139031/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[20, 71, 82, 3, 98, 40, 67],⟨areaIndex (4,7,8),true,(1476/15625)⟩⟩, .regular ⟨.polynomial 17,[21, 70, 81, 4, 13, 0, 66],⟨areaIndex (3,7,8),true,(100533/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(100533/1000000)⟩, ⟨areaIndex (4,7,8),true,(1476/15625)⟩, ⟨areaIndex (2,3,7),true,(139031/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(197173/1000000)⟩, ⟨areaIndex (0,7,9),true,(133313/1000000)⟩, ⟨areaIndex (0,7,8),true,(2421/25000)⟩,
   ⟨areaIndex (5,8,9),true,(4171/25000)⟩, ⟨areaIndex (3,5,8),true,(173467/1000000)⟩, ⟨areaIndex (5,7,9),true,(41173/250000)⟩,
   ⟨areaIndex (4,7,9),true,(87383/500000)⟩, ⟨areaIndex (2,7,8),true,(97247/1000000)⟩, ⟨areaIndex (4,5,9),true,(10253/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 18,[100, 71, 11, 5, 97, 73, 66],⟨areaIndex (4,7,8),true,(47297/500000)⟩⟩, .regular ⟨.polynomial 23,[99, 68, 4],⟨areaIndex (0,8,9),false,(561701/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 7, 75],⟨areaIndex (0,5,7),true,(74999/250000)⟩⟩, .regular ⟨.polynomial 37,[69, 7, 11],⟨areaIndex (0,5,7),false,(72587/125000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 8, 75],⟨areaIndex (0,8,9),true,(323153/1000000)⟩⟩, .regular ⟨.polynomial 38,[38, 92, 12],⟨areaIndex (2,3,8),false,(640533/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[93, 16, 79],⟨areaIndex (2,5,7),true,(283247/1000000)⟩⟩, .regular ⟨.polynomial 40,[17, 37, 78],⟨areaIndex (2,8,9),true,(90633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[77, 32, 5, 110, 113, 100, 94],⟨areaIndex (2,7,9),true,(87447/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[76, 12, 4, 107, 109, 105],⟨areaIndex (0,5,8),true,(111043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[77, 13, 5, 108, 76, 21],⟨areaIndex (5,8,9),false,(410549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[7, 84, 16, 1, 33, 95, 36],⟨areaIndex (3,4,8),true,(211309/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(211309/1000000)⟩, ⟨areaIndex (5,8,9),false,(410549/1000000)⟩, ⟨areaIndex (0,5,8),true,(111043/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(87447/500000)⟩, ⟨areaIndex (2,8,9),true,(90633/250000)⟩, ⟨areaIndex (2,5,7),true,(283247/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(640533/1000000)⟩, ⟨areaIndex (0,8,9),true,(323153/1000000)⟩, ⟨areaIndex (0,5,7),false,(72587/125000)⟩,
   ⟨areaIndex (0,5,7),true,(74999/250000)⟩, ⟨areaIndex (0,8,9),false,(561701/1000000)⟩, ⟨areaIndex (4,7,8),true,(47297/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[8, 85, 17, 2, 109, 23, 21],⟨areaIndex (4,8,9),true,(52767/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[11, 84, 17, 18, 35, 1, 95],⟨areaIndex (3,4,7),true,(221233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[12, 85, 18, 19, 35, 21, 27],⟨areaIndex (3,5,7),true,(217569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[9, 15, 25, 17, 106, 99, 90],⟨areaIndex (4,5,7),true,(122193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[77, 22, 8, 103, 123, 112],⟨areaIndex (0,5,8),true,(58309/500000)⟩⟩, .regular ⟨.polynomial 28,[17, 16],⟨areaIndex (0,3,4),true,(701977/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 91],⟨areaIndex (0,3,5),true,(700383/1000000)⟩⟩, .regular ⟨.polynomial 41,[18, 90],⟨areaIndex (0,4,9),true,(173611/250000)⟩⟩,
   .regular ⟨.polynomial 30,[20, 93],⟨areaIndex (2,3,5),true,(700383/1000000)⟩⟩, .regular ⟨.polynomial 0,[91, 123, 7],⟨areaIndex (0,4,7),false,(514331/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[92, 120, 10],⟨areaIndex (0,3,8),false,(104851/200000)⟩⟩, .regular ⟨.polynomial 1,[92, 125, 8],⟨areaIndex (0,5,7),false,(142033/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(142033/250000)⟩, ⟨areaIndex (0,3,8),false,(104851/200000)⟩, ⟨areaIndex (0,4,7),false,(514331/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(700383/1000000)⟩, ⟨areaIndex (0,4,9),true,(173611/250000)⟩, ⟨areaIndex (0,3,5),true,(700383/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(701977/1000000)⟩, ⟨areaIndex (0,5,8),true,(58309/500000)⟩, ⟨areaIndex (4,5,7),true,(122193/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(217569/1000000)⟩, ⟨areaIndex (3,4,7),true,(221233/1000000)⟩, ⟨areaIndex (4,8,9),true,(52767/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 32,[34, 15, 95],⟨areaIndex (2,8,9),true,(365141/1000000)⟩⟩, .regular ⟨.polynomial 3,[134, 107, 7, 117, 57],⟨areaIndex (0,3,9),true,(15587/125000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 108, 118, 110, 58],⟨areaIndex (3,5,9),true,(1599/15625)⟩⟩, .regular ⟨.polynomial 5,[118, 0, 113, 111, 60],⟨areaIndex (4,5,9),true,(102639/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 99, 23, 101, 17],⟨areaIndex (0,7,8),true,(99619/1000000)⟩⟩, .regular ⟨.polynomial 34,[116, 100, 4, 102, 18],⟨areaIndex (2,7,8),true,(5189/50000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 4, 101, 12, 17, 132, 7],⟨areaIndex (4,7,9),true,(46117/250000)⟩⟩, .regular ⟨.polynomial 9,[104, 5, 102, 12, 37, 133, 8],⟨areaIndex (5,7,9),true,(175961/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 130, 105, 14, 32, 132, 10],⟨areaIndex (3,5,8),true,(2882/15625)⟩⟩, .regular ⟨.polynomial 11,[106, 13, 104, 133, 1, 131, 11],⟨areaIndex (5,8,9),true,(871/5000)⟩⟩,
   .regular ⟨.polynomial 12,[136, 120, 112, 141, 8, 27, 67],⟨areaIndex (0,7,9),true,(67029/500000)⟩⟩, .regular ⟨.polynomial 14,[133, 3, 30, 19, 15, 108, 11],⟨areaIndex (4,8,9),true,(211983/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(211983/1000000)⟩, ⟨areaIndex (0,7,9),true,(67029/500000)⟩, ⟨areaIndex (5,8,9),true,(871/5000)⟩,
   ⟨areaIndex (3,5,8),true,(2882/15625)⟩, ⟨areaIndex (5,7,9),true,(175961/1000000)⟩, ⟨areaIndex (4,7,9),true,(46117/250000)⟩,
   ⟨areaIndex (2,7,8),true,(5189/50000)⟩, ⟨areaIndex (0,7,8),true,(99619/1000000)⟩, ⟨areaIndex (4,5,9),true,(102639/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(1599/15625)⟩, ⟨areaIndex (0,3,9),true,(15587/125000)⟩, ⟨areaIndex (2,8,9),true,(365141/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[145, 4, 138, 122, 142, 9, 102],⟨areaIndex (2,3,7),true,(71241/500000)⟩⟩, .regular ⟨.polynomial 16,[19, 110, 121, 8, 137, 37, 106],⟨areaIndex (4,7,8),true,(95479/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[20, 109, 120, 9, 12, 0, 105],⟨areaIndex (3,7,8),true,(101487/1000000)⟩⟩, .regular ⟨.polynomial 23,[137, 106, 3],⟨areaIndex (0,8,9),false,(546891/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[23, 11, 113],⟨areaIndex (0,5,7),true,(309237/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 6, 112],⟨areaIndex (0,8,9),true,(326677/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[75, 129, 9],⟨areaIndex (2,3,8),false,(39347/62500)⟩⟩, .regular ⟨.polynomial 39,[130, 13, 116],⟨areaIndex (2,5,7),true,(14489/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[113, 29, 3, 146, 149, 136, 130],⟨areaIndex (2,7,9),true,(177137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[112, 9, 3, 143, 111, 17],⟨areaIndex (5,8,9),false,(25403/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[22, 119, 17, 29, 28, 130, 32],⟨areaIndex (3,4,8),true,(219007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[23, 120, 18, 30, 27, 19, 16],⟨areaIndex (4,8,9),true,(21631/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(21631/100000)⟩, ⟨areaIndex (3,4,8),true,(219007/1000000)⟩, ⟨areaIndex (5,8,9),false,(25403/62500)⟩,
   ⟨areaIndex (2,7,9),true,(177137/1000000)⟩, ⟨areaIndex (2,5,7),true,(14489/50000)⟩, ⟨areaIndex (2,3,8),false,(39347/62500)⟩,
   ⟨areaIndex (0,8,9),true,(326677/1000000)⟩, ⟨areaIndex (0,5,7),true,(309237/1000000)⟩, ⟨areaIndex (0,8,9),false,(546891/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(101487/1000000)⟩, ⟨areaIndex (4,7,8),true,(95479/1000000)⟩, ⟨areaIndex (2,3,7),true,(71241/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[8, 119, 13, 19, 30, 1, 130],⟨areaIndex (3,4,7),true,(45489/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[9, 120, 14, 20, 30, 16, 22],⟨areaIndex (3,5,7),true,(224163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[7, 11, 20, 13, 141, 134, 125],⟨areaIndex (4,5,7),true,(15373/125000)⟩⟩, .regular ⟨.polynomial 28,[12, 13],⟨areaIndex (0,3,4),true,(87977/125000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 125],⟨areaIndex (0,3,5),true,(701337/1000000)⟩⟩, .regular ⟨.polynomial 41,[15, 124],⟨areaIndex (0,4,9),true,(695329/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 127],⟨areaIndex (2,3,5),true,(701337/1000000)⟩⟩, .regular ⟨.polynomial 0,[125, 157, 6],⟨areaIndex (0,4,7),false,(508119/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[126, 154, 9],⟨areaIndex (0,3,8),false,(516557/1000000)⟩⟩, .regular ⟨.polynomial 1,[126, 159, 7],⟨areaIndex (0,5,7),false,(280769/500000)⟩⟩,
   .regular ⟨.polynomial 32,[28, 13, 129],⟨areaIndex (2,8,9),true,(373917/1000000)⟩⟩, .regular ⟨.polynomial 3,[168, 141, 7, 151, 91],⟨areaIndex (0,3,9),true,(62467/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(62467/500000)⟩, ⟨areaIndex (2,8,9),true,(373917/1000000)⟩, ⟨areaIndex (0,5,7),false,(280769/500000)⟩,
   ⟨areaIndex (0,3,8),false,(516557/1000000)⟩, ⟨areaIndex (0,4,7),false,(508119/1000000)⟩, ⟨areaIndex (2,3,5),true,(701337/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(695329/1000000)⟩, ⟨areaIndex (0,3,5),true,(701337/1000000)⟩, ⟨areaIndex (0,3,4),true,(87977/125000)⟩,
   ⟨areaIndex (4,5,7),true,(15373/125000)⟩, ⟨areaIndex (3,5,7),true,(224163/1000000)⟩, ⟨areaIndex (3,4,7),true,(45489/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 33,[5, 142, 152, 144, 92],⟨areaIndex (3,5,9),true,(102459/1000000)⟩⟩, .regular ⟨.polynomial 43,[168, 28, 8, 148, 94],⟨areaIndex (0,5,8),true,(59713/500000)⟩⟩,
   .regular ⟨.polynomial 5,[153, 1, 148, 146, 95],⟨areaIndex (4,5,9),true,(102677/1000000)⟩⟩, .regular ⟨.polynomial 42,[1, 134, 21, 136, 17],⟨areaIndex (0,7,8),true,(102073/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[151, 135, 5, 137, 18],⟨areaIndex (2,7,8),true,(26709/250000)⟩⟩, .regular ⟨.polynomial 8,[27, 5, 136, 13, 17, 167, 8],⟨areaIndex (4,7,9),true,(151/800)⟩⟩,
   .regular ⟨.polynomial 9,[139, 6, 137, 13, 32, 168, 9],⟨areaIndex (5,7,9),true,(180123/1000000)⟩⟩, .regular ⟨.polynomial 35,[17, 165, 140, 15, 28, 167, 11],⟨areaIndex (3,5,8),true,(188421/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[141, 14, 139, 168, 1, 166, 12],⟨areaIndex (5,8,9),true,(177253/1000000)⟩⟩, .regular ⟨.polynomial 12,[171, 155, 147, 176, 9, 25, 102],⟨areaIndex (0,7,9),true,(16879/125000)⟩⟩,
   .regular ⟨.polynomial 14,[168, 3, 28, 19, 16, 143, 12],⟨areaIndex (4,8,9),true,(43307/200000)⟩⟩, .regular ⟨.polynomial 16,[19, 144, 155, 7, 171, 32, 140],⟨areaIndex (4,7,8),true,(48017/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(48017/500000)⟩, ⟨areaIndex (4,8,9),true,(43307/200000)⟩, ⟨areaIndex (0,7,9),true,(16879/125000)⟩,
   ⟨areaIndex (5,8,9),true,(177253/1000000)⟩, ⟨areaIndex (3,5,8),true,(188421/1000000)⟩, ⟨areaIndex (5,7,9),true,(180123/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(151/800)⟩, ⟨areaIndex (2,7,8),true,(26709/250000)⟩, ⟨areaIndex (0,7,8),true,(102073/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(102677/1000000)⟩, ⟨areaIndex (0,5,8),true,(59713/500000)⟩, ⟨areaIndex (3,5,9),true,(102459/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 17,[20, 143, 154, 8, 12, 0, 139],⟨areaIndex (3,7,8),true,(102063/1000000)⟩⟩, .regular ⟨.polynomial 23,[171, 140, 2],⟨areaIndex (0,8,9),false,(542339/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 10, 147],⟨areaIndex (0,5,7),true,(314499/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 5, 146],⟨areaIndex (0,8,9),true,(66021/200000)⟩⟩,
   .regular ⟨.polynomial 39,[163, 11, 149],⟨areaIndex (2,5,7),true,(73209/250000)⟩⟩, .regular ⟨.polynomial 40,[12, 32, 148],⟨areaIndex (2,8,9),true,(376973/1000000)⟩⟩,
   .support 44 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 4] ⟨areaIndex (0,2,9),true,(88561/500000)⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[148, 29, 4, 181, 0, 171, 165],⟨areaIndex (2,7,9),true,(44517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[147, 9, 4, 178, 146, 17],⟨areaIndex (5,8,9),false,(100621/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[23, 154, 17, 19, 29, 165, 32],⟨areaIndex (3,4,8),true,(111377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[24, 155, 18, 20, 28, 19, 16],⟨areaIndex (4,8,9),true,(43827/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[9, 154, 13, 19, 31, 1, 165],⟨areaIndex (3,4,7),true,(7189/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(7189/31250)⟩, ⟨areaIndex (4,8,9),true,(43827/200000)⟩, ⟨areaIndex (3,4,8),true,(111377/500000)⟩,
   ⟨areaIndex (5,8,9),false,(100621/250000)⟩, ⟨areaIndex (2,7,9),true,(44517/250000)⟩, ⟨areaIndex (0,2,9),true,(88561/500000)⟩,
   ⟨areaIndex (2,8,9),true,(376973/1000000)⟩, ⟨areaIndex (2,5,7),true,(73209/250000)⟩, ⟨areaIndex (0,8,9),true,(66021/200000)⟩,
   ⟨areaIndex (0,5,7),true,(314499/1000000)⟩, ⟨areaIndex (0,8,9),false,(542339/1000000)⟩, ⟨areaIndex (3,7,8),true,(102063/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[10, 155, 14, 20, 31, 16, 23],⟨areaIndex (3,5,7),true,(226557/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 13],⟨areaIndex (0,3,4),true,(704947/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 159],⟨areaIndex (0,3,5),true,(701913/1000000)⟩⟩, .regular ⟨.polynomial 41,[15, 158],⟨areaIndex (0,4,9),true,(173971/250000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 161],⟨areaIndex (2,3,5),true,(701913/1000000)⟩⟩, .regular ⟨.polynomial 0,[159, 191, 5],⟨areaIndex (0,4,7),false,(126379/250000)⟩⟩,
   .regular ⟨.polynomial 31,[160, 188, 8],⟨areaIndex (0,3,8),false,(51281/100000)⟩⟩, .regular ⟨.polynomial 1,[160, 193, 6],⟨areaIndex (0,5,7),false,(69893/125000)⟩⟩,
   .regular ⟨.polynomial 45,[159, 190, 9],⟨areaIndex (0,8,9),false,(539739/1000000)⟩⟩, .regular ⟨.polynomial 32,[28, 13, 164],⟨areaIndex (2,8,9),true,(23619/62500)⟩⟩,
   .regular ⟨.polynomial 3,[203, 176, 8, 186, 126],⟨areaIndex (0,3,9),true,(3127/25000)⟩⟩, .regular ⟨.polynomial 33,[6, 177, 187, 179, 127],⟨areaIndex (3,5,9),true,(102533/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(102533/1000000)⟩, ⟨areaIndex (0,3,9),true,(3127/25000)⟩, ⟨areaIndex (2,8,9),true,(23619/62500)⟩,
   ⟨areaIndex (0,8,9),false,(539739/1000000)⟩, ⟨areaIndex (0,5,7),false,(69893/125000)⟩, ⟨areaIndex (0,3,8),false,(51281/100000)⟩,
   ⟨areaIndex (0,4,7),false,(126379/250000)⟩, ⟨areaIndex (2,3,5),true,(701913/1000000)⟩, ⟨areaIndex (0,4,9),true,(173971/250000)⟩,
   ⟨areaIndex (0,3,5),true,(701913/1000000)⟩, ⟨areaIndex (0,3,4),true,(704947/1000000)⟩, ⟨areaIndex (3,5,7),true,(226557/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 43,[203, 28, 9, 183, 129],⟨areaIndex (0,5,8),true,(120509/1000000)⟩⟩, .regular ⟨.polynomial 5,[188, 1, 183, 181, 130],⟨areaIndex (4,5,9),true,(102699/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 169, 22, 171, 17],⟨areaIndex (0,7,8),true,(104121/1000000)⟩⟩, .regular ⟨.polynomial 34,[186, 170, 5, 172, 18],⟨areaIndex (2,7,8),true,(108809/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[28, 5, 171, 14, 17, 202, 9],⟨areaIndex (4,7,9),true,(191009/1000000)⟩⟩, .regular ⟨.polynomial 9,[174, 6, 172, 14, 32, 203, 10],⟨areaIndex (5,7,9),true,(182123/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 200, 175, 16, 29, 202, 12],⟨areaIndex (3,5,8),true,(38029/200000)⟩⟩, .regular ⟨.polynomial 11,[176, 15, 174, 203, 1, 201, 13],⟨areaIndex (5,8,9),true,(44659/250000)⟩⟩,
   .regular ⟨.polynomial 12,[206, 190, 182, 211, 9, 27, 137],⟨areaIndex (0,7,9),true,(271/2000)⟩⟩, .regular ⟨.polynomial 16,[19, 178, 189, 6, 205, 32, 174],⟨areaIndex (4,7,8),true,(6027/62500)⟩⟩,
   .regular ⟨.polynomial 17,[20, 177, 188, 7, 11, 0, 173],⟨areaIndex (3,7,8),true,(20497/200000)⟩⟩, .regular ⟨.polynomial 24,[10, 8, 180],⟨areaIndex (0,5,7),true,(31763/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(31763/100000)⟩, ⟨areaIndex (3,7,8),true,(20497/200000)⟩, ⟨areaIndex (4,7,8),true,(6027/62500)⟩,
   ⟨areaIndex (0,7,9),true,(271/2000)⟩, ⟨areaIndex (5,8,9),true,(44659/250000)⟩, ⟨areaIndex (3,5,8),true,(38029/200000)⟩,
   ⟨areaIndex (5,7,9),true,(182123/1000000)⟩, ⟨areaIndex (4,7,9),true,(191009/1000000)⟩, ⟨areaIndex (2,7,8),true,(108809/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(104121/1000000)⟩, ⟨areaIndex (4,5,9),true,(102699/1000000)⟩, ⟨areaIndex (0,5,8),true,(120509/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 25,[9, 3, 179],⟨areaIndex (0,8,9),true,(332621/1000000)⟩⟩, .regular ⟨.polynomial 39,[196, 9, 182],⟨areaIndex (2,5,7),true,(294809/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 30, 181],⟨areaIndex (2,8,9),true,(379877/1000000)⟩⟩, .support 44 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 18] ⟨areaIndex (0,2,9),true,(44863/250000)⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[181, 27, 4, 214, 0, 204, 198],⟨areaIndex (2,7,9),true,(89449/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[180, 30, 4, 211, 179, 15],⟨areaIndex (5,8,9),false,(399577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[22, 187, 15, 17, 28, 198, 30],⟨areaIndex (3,4,8),true,(224319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[23, 188, 16, 18, 27, 17, 14],⟨areaIndex (4,8,9),true,(220393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[23, 187, 11, 17, 30, 1, 198],⟨areaIndex (3,4,7),true,(231409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[24, 188, 12, 18, 30, 14, 21],⟨areaIndex (3,5,7),true,(56951/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[179, 14, 7, 205, 151, 210],⟨areaIndex (2,3,8),false,(15493/25000)⟩⟩, .regular ⟨.polynomial 28,[12, 13],⟨areaIndex (0,3,4),true,(705767/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(705767/1000000)⟩, ⟨areaIndex (2,3,8),false,(15493/25000)⟩, ⟨areaIndex (3,5,7),true,(56951/250000)⟩,
   ⟨areaIndex (3,4,7),true,(231409/1000000)⟩, ⟨areaIndex (4,8,9),true,(220393/1000000)⟩, ⟨areaIndex (3,4,8),true,(224319/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(399577/1000000)⟩, ⟨areaIndex (2,7,9),true,(89449/500000)⟩, ⟨areaIndex (0,2,9),true,(44863/250000)⟩,
   ⟨areaIndex (2,8,9),true,(379877/1000000)⟩, ⟨areaIndex (2,5,7),true,(294809/1000000)⟩, ⟨areaIndex (0,8,9),true,(332621/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 29,[13, 193],⟨areaIndex (0,3,5),true,(140467/200000)⟩⟩, .regular ⟨.polynomial 41,[15, 192],⟨areaIndex (0,4,9),true,(348141/500000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 195],⟨areaIndex (2,3,5),true,(140467/200000)⟩⟩, .regular ⟨.polynomial 0,[193, 225, 6],⟨areaIndex (0,4,7),false,(100831/200000)⟩⟩,
   .regular ⟨.polynomial 31,[194, 222, 9],⟨areaIndex (0,3,8),false,(102249/200000)⟩⟩, .regular ⟨.polynomial 1,[194, 227, 7],⟨areaIndex (0,5,7),false,(557897/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[193, 224, 10],⟨areaIndex (0,8,9),false,(538481/1000000)⟩⟩, .regular ⟨.polynomial 32,[27, 14, 198],⟨areaIndex (2,8,9),true,(380707/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[237, 210, 8, 220, 160],⟨areaIndex (0,3,9),true,(25037/200000)⟩⟩, .regular ⟨.polynomial 33,[6, 211, 221, 213, 161],⟨areaIndex (3,5,9),true,(25647/250000)⟩⟩,
   .regular ⟨.polynomial 43,[237, 27, 9, 217, 163],⟨areaIndex (0,5,8),true,(30249/250000)⟩⟩, .regular ⟨.polynomial 5,[222, 1, 217, 215, 164],⟨areaIndex (4,5,9),true,(25679/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(25679/250000)⟩, ⟨areaIndex (0,5,8),true,(30249/250000)⟩, ⟨areaIndex (3,5,9),true,(25647/250000)⟩,
   ⟨areaIndex (0,3,9),true,(25037/200000)⟩, ⟨areaIndex (2,8,9),true,(380707/1000000)⟩, ⟨areaIndex (0,8,9),false,(538481/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(557897/1000000)⟩, ⟨areaIndex (0,3,8),false,(102249/200000)⟩, ⟨areaIndex (0,4,7),false,(100831/200000)⟩,
   ⟨areaIndex (2,3,5),true,(140467/200000)⟩, ⟨areaIndex (0,4,9),true,(348141/500000)⟩, ⟨areaIndex (0,3,5),true,(140467/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 42,[1, 203, 23, 205, 18],⟨areaIndex (0,7,8),true,(105577/1000000)⟩⟩, .regular ⟨.polynomial 34,[220, 204, 5, 206, 19],⟨areaIndex (2,7,8),true,(110253/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[207, 5, 205, 13, 30, 236, 9],⟨areaIndex (5,7,9),true,(45757/250000)⟩⟩, .regular ⟨.polynomial 35,[17, 233, 208, 15, 28, 235, 11],⟨areaIndex (3,5,8),true,(95559/500000)⟩⟩,
   .regular ⟨.polynomial 11,[209, 14, 207, 236, 1, 234, 12],⟨areaIndex (5,8,9),true,(179359/1000000)⟩⟩, .regular ⟨.polynomial 12,[239, 223, 215, 244, 8, 27, 170],⟨areaIndex (0,7,9),true,(67903/500000)⟩⟩,
   .regular ⟨.polynomial 46,[245, 216, 224, 240, 26, 20, 204],⟨areaIndex (2,3,7),true,(144703/1000000)⟩⟩, .regular ⟨.polynomial 16,[19, 212, 223, 6, 239, 32, 208],⟨areaIndex (4,7,8),true,(96717/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[20, 211, 222, 7, 11, 0, 207],⟨areaIndex (3,7,8),true,(25697/250000)⟩⟩, .regular ⟨.polynomial 24,[10, 8, 214],⟨areaIndex (0,5,7),true,(319573/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 4, 213],⟨areaIndex (0,8,9),true,(334383/1000000)⟩⟩, .regular ⟨.polynomial 39,[230, 9, 216],⟨areaIndex (2,5,7),true,(296253/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(296253/1000000)⟩, ⟨areaIndex (0,8,9),true,(334383/1000000)⟩, ⟨areaIndex (0,5,7),true,(319573/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(25697/250000)⟩, ⟨areaIndex (4,7,8),true,(96717/1000000)⟩, ⟨areaIndex (2,3,7),true,(144703/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(67903/500000)⟩, ⟨areaIndex (5,8,9),true,(179359/1000000)⟩, ⟨areaIndex (3,5,8),true,(95559/500000)⟩,
   ⟨areaIndex (5,7,9),true,(45757/250000)⟩, ⟨areaIndex (2,7,8),true,(110253/1000000)⟩, ⟨areaIndex (0,7,8),true,(105577/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 40,[10, 31, 215],⟨areaIndex (2,8,9),true,(382151/1000000)⟩⟩, .support 44 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 18] ⟨areaIndex (0,2,9),true,(45249/250000)⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[215, 28, 4, 248, 0, 238, 232],⟨areaIndex (2,7,9),true,(179421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,3, true⟩,[214, 31, 4, 245, 217, 18],⟨areaIndex (0,3,8),false,(1594/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[215, 32, 5, 246, 214, 16],⟨areaIndex (5,8,9),false,(397541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[23, 222, 16, 18, 29, 233, 32],⟨areaIndex (3,4,8),true,(56291/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[23, 221, 12, 17, 30, 0, 232],⟨areaIndex (3,4,7),true,(232161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[24, 222, 13, 18, 30, 15, 21],⟨areaIndex (3,5,7),true,(14281/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[33, 11, 18, 13, 243, 236, 227],⟨areaIndex (4,5,7),true,(2477/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[214, 16, 8, 240, 186, 245],⟨areaIndex (2,3,8),false,(618981/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 14],⟨areaIndex (0,3,4),true,(141271/200000)⟩⟩, .regular ⟨.polynomial 29,[14, 228],⟨areaIndex (0,3,5),true,(351319/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(351319/500000)⟩, ⟨areaIndex (0,3,4),true,(141271/200000)⟩, ⟨areaIndex (2,3,8),false,(618981/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(2477/20000)⟩, ⟨areaIndex (3,5,7),true,(14281/62500)⟩, ⟨areaIndex (3,4,7),true,(232161/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(56291/250000)⟩, ⟨areaIndex (5,8,9),false,(397541/1000000)⟩, ⟨areaIndex (0,3,8),false,(1594/3125)⟩,
   ⟨areaIndex (2,7,9),true,(179421/1000000)⟩, ⟨areaIndex (0,2,9),true,(45249/250000)⟩, ⟨areaIndex (2,8,9),true,(382151/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 41,[16, 227],⟨areaIndex (0,4,9),true,(696567/1000000)⟩⟩, .regular ⟨.polynomial 30,[16, 230],⟨areaIndex (2,3,5),true,(351319/500000)⟩⟩,
   .regular ⟨.polynomial 0,[228, 260, 7],⟨areaIndex (0,4,7),false,(503403/1000000)⟩⟩, .regular ⟨.polynomial 1,[228, 261, 7],⟨areaIndex (0,5,7),false,(111441/200000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 13, 231],⟨areaIndex (2,8,9),true,(191337/500000)⟩⟩, .regular ⟨.polynomial 3,[270, 243, 6, 253, 193],⟨areaIndex (0,3,9),true,(125261/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 244, 254, 246, 194],⟨areaIndex (3,5,9),true,(102627/1000000)⟩⟩, .regular ⟨.polynomial 43,[270, 27, 7, 250, 196],⟨areaIndex (0,5,8),true,(60639/500000)⟩⟩,
   .regular ⟨.polynomial 5,[255, 1, 250, 248, 197],⟨areaIndex (4,5,9),true,(12841/125000)⟩⟩, .regular ⟨.polynomial 42,[1, 236, 22, 238, 16],⟨areaIndex (0,7,8),true,(26649/250000)⟩⟩,
   .regular ⟨.polynomial 34,[253, 237, 5, 239, 17],⟨areaIndex (2,7,8),true,(55639/500000)⟩⟩, .regular ⟨.polynomial 9,[240, 5, 238, 11, 30, 269, 19],⟨areaIndex (5,7,9),true,(183647/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(183647/1000000)⟩, ⟨areaIndex (2,7,8),true,(55639/500000)⟩, ⟨areaIndex (0,7,8),true,(26649/250000)⟩,
   ⟨areaIndex (4,5,9),true,(12841/125000)⟩, ⟨areaIndex (0,5,8),true,(60639/500000)⟩, ⟨areaIndex (3,5,9),true,(102627/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(125261/1000000)⟩, ⟨areaIndex (2,8,9),true,(191337/500000)⟩, ⟨areaIndex (0,5,7),false,(111441/200000)⟩,
   ⟨areaIndex (0,4,7),false,(503403/1000000)⟩, ⟨areaIndex (2,3,5),true,(351319/500000)⟩, ⟨areaIndex (0,4,9),true,(696567/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 35,[16, 266, 241, 13, 27, 268, 9],⟨areaIndex (3,5,8),true,(11981/62500)⟩⟩, .regular ⟨.polynomial 11,[242, 12, 240, 269, 1, 267, 10],⟨areaIndex (5,8,9),true,(89897/500000)⟩⟩,
   .regular ⟨.polynomial 12,[272, 256, 248, 277, 8, 26, 203],⟨areaIndex (0,7,9),true,(136031/1000000)⟩⟩, .regular ⟨.polynomial 46,[278, 249, 257, 273, 25, 19, 237],⟨areaIndex (2,3,7),true,(72623/500000)⟩⟩,
   .regular ⟨.polynomial 14,[270, 4, 29, 19, 15, 245, 12],⟨areaIndex (4,8,9),true,(110617/500000)⟩⟩, .regular ⟨.polynomial 16,[18, 246, 257, 7, 273, 32, 242],⟨areaIndex (4,7,8),true,(2423/25000)⟩⟩,
   .regular ⟨.polynomial 17,[19, 245, 256, 8, 12, 0, 241],⟨areaIndex (3,7,8),true,(51501/500000)⟩⟩, .regular ⟨.polynomial 23,[273, 242, 2],⟨areaIndex (0,8,9),false,(13441/25000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 10, 249],⟨areaIndex (0,5,7),true,(160437/500000)⟩⟩, .regular ⟨.polynomial 25,[11, 6, 248],⟨areaIndex (0,8,9),true,(335627/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[265, 11, 251],⟨areaIndex (2,5,7),true,(148639/500000)⟩⟩, .regular ⟨.polynomial 40,[12, 32, 250],⟨areaIndex (2,8,9),true,(383699/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(383699/1000000)⟩, ⟨areaIndex (2,5,7),true,(148639/500000)⟩, ⟨areaIndex (0,8,9),true,(335627/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(160437/500000)⟩, ⟨areaIndex (0,8,9),false,(13441/25000)⟩, ⟨areaIndex (3,7,8),true,(51501/500000)⟩,
   ⟨areaIndex (4,7,8),true,(2423/25000)⟩, ⟨areaIndex (4,8,9),true,(110617/500000)⟩, ⟨areaIndex (2,3,7),true,(72623/500000)⟩,
   ⟨areaIndex (0,7,9),true,(136031/1000000)⟩, ⟨areaIndex (5,8,9),true,(89897/500000)⟩, ⟨areaIndex (3,5,8),true,(11981/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.support 44 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 4] ⟨areaIndex (0,2,9),true,(36409/200000)⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[250, 29, 4, 283, 0, 273, 267],⟨areaIndex (2,7,9),true,(179763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,3, true⟩,[249, 9, 4, 280, 252, 20],⟨areaIndex (0,3,8),false,(254627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[250, 10, 5, 281, 249, 18],⟨areaIndex (5,8,9),false,(396103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[24, 257, 18, 20, 29, 268, 33],⟨areaIndex (3,4,8),true,(11283/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[9, 256, 14, 19, 30, 0, 267],⟨areaIndex (3,4,7),true,(116331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[10, 257, 15, 20, 30, 17, 23],⟨areaIndex (3,5,7),true,(228951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[33, 12, 20, 15, 278, 271, 262],⟨areaIndex (4,5,7),true,(123951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[249, 18, 8, 275, 221, 280],⟨areaIndex (2,3,8),false,(618537/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 15],⟨areaIndex (0,3,4),true,(176693/250000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 263],⟨areaIndex (0,3,5),true,(175713/250000)⟩⟩, .regular ⟨.polynomial 41,[17, 262],⟨areaIndex (0,4,9),true,(69677/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(69677/100000)⟩, ⟨areaIndex (0,3,5),true,(175713/250000)⟩, ⟨areaIndex (0,3,4),true,(176693/250000)⟩,
   ⟨areaIndex (2,3,8),false,(618537/1000000)⟩, ⟨areaIndex (4,5,7),true,(123951/1000000)⟩, ⟨areaIndex (3,5,7),true,(228951/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(116331/500000)⟩, ⟨areaIndex (3,4,8),true,(11283/50000)⟩, ⟨areaIndex (5,8,9),false,(396103/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(254627/500000)⟩, ⟨areaIndex (2,7,9),true,(179763/1000000)⟩, ⟨areaIndex (0,2,9),true,(36409/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[17, 265],⟨areaIndex (2,3,5),true,(175713/250000)⟩⟩, .regular ⟨.polynomial 0,[263, 295, 7],⟨areaIndex (0,4,7),false,(251451/500000)⟩⟩,
   .regular ⟨.polynomial 1,[263, 296, 7],⟨areaIndex (0,5,7),false,(2227/4000)⟩⟩, .regular ⟨.polynomial 32,[28, 13, 266],⟨areaIndex (2,8,9),true,(384041/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[305, 278, 6, 288, 228],⟨areaIndex (0,3,9),true,(25063/200000)⟩⟩, .regular ⟨.polynomial 33,[4, 279, 289, 281, 229],⟨areaIndex (3,5,9),true,(51327/500000)⟩⟩,
   .regular ⟨.polynomial 43,[305, 29, 7, 285, 231],⟨areaIndex (0,5,8),true,(121449/1000000)⟩⟩, .regular ⟨.polynomial 5,[290, 1, 285, 283, 232],⟨areaIndex (4,5,9),true,(102737/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 271, 22, 273, 16],⟨areaIndex (0,7,8),true,(21463/200000)⟩⟩, .regular ⟨.polynomial 34,[288, 272, 5, 274, 17],⟨areaIndex (2,7,8),true,(112003/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[275, 5, 273, 11, 32, 304, 19],⟨areaIndex (5,7,9),true,(184073/1000000)⟩⟩, .regular ⟨.polynomial 35,[16, 301, 276, 13, 28, 303, 9],⟨areaIndex (3,5,8),true,(192087/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(192087/1000000)⟩, ⟨areaIndex (5,7,9),true,(184073/1000000)⟩, ⟨areaIndex (2,7,8),true,(112003/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(21463/200000)⟩, ⟨areaIndex (4,5,9),true,(102737/1000000)⟩, ⟨areaIndex (0,5,8),true,(121449/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(51327/500000)⟩, ⟨areaIndex (0,3,9),true,(25063/200000)⟩, ⟨areaIndex (2,8,9),true,(384041/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(2227/4000)⟩, ⟨areaIndex (0,4,7),false,(251451/500000)⟩, ⟨areaIndex (2,3,5),true,(175713/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 11,[277, 12, 275, 304, 1, 302, 10],⟨areaIndex (5,8,9),true,(180089/1000000)⟩⟩, .regular ⟨.polynomial 12,[307, 291, 283, 312, 8, 26, 238],⟨areaIndex (0,7,9),true,(13619/100000)⟩⟩,
   .regular ⟨.polynomial 46,[313, 284, 292, 308, 25, 19, 272],⟨areaIndex (2,3,7),true,(145613/1000000)⟩⟩, .regular ⟨.polynomial 14,[305, 4, 29, 19, 15, 280, 12],⟨areaIndex (4,8,9),true,(110929/500000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 281, 292, 7, 308, 33, 277],⟨areaIndex (4,7,8),true,(48531/500000)⟩⟩, .regular ⟨.polynomial 17,[19, 280, 291, 8, 12, 0, 276],⟨areaIndex (3,7,8),true,(103153/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[308, 277, 2],⟨areaIndex (0,8,9),false,(67127/125000)⟩⟩, .regular ⟨.polynomial 24,[12, 10, 284],⟨areaIndex (0,5,7),true,(80441/250000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 6, 283],⟨areaIndex (0,8,9),true,(67301/200000)⟩⟩, .regular ⟨.polynomial 39,[300, 11, 286],⟨areaIndex (2,5,7),true,(298003/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 32, 285],⟨areaIndex (2,8,9),true,(192383/500000)⟩⟩, .support 44 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 4] ⟨areaIndex (0,2,9),true,(91393/500000)⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(91393/500000)⟩, ⟨areaIndex (2,8,9),true,(192383/500000)⟩, ⟨areaIndex (2,5,7),true,(298003/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(67301/200000)⟩, ⟨areaIndex (0,5,7),true,(80441/250000)⟩, ⟨areaIndex (0,8,9),false,(67127/125000)⟩,
   ⟨areaIndex (3,7,8),true,(103153/1000000)⟩, ⟨areaIndex (4,7,8),true,(48531/500000)⟩, ⟨areaIndex (4,8,9),true,(110929/500000)⟩,
   ⟨areaIndex (2,3,7),true,(145613/1000000)⟩, ⟨areaIndex (0,7,9),true,(13619/100000)⟩, ⟨areaIndex (5,8,9),true,(180089/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[285, 29, 4, 318, 0, 308, 302],⟨areaIndex (2,7,9),true,(90001/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,3, true⟩,[284, 9, 4, 315, 287, 20],⟨areaIndex (0,3,8),false,(508641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[285, 10, 5, 316, 284, 18],⟨areaIndex (5,8,9),false,(24693/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[24, 292, 18, 20, 29, 303, 33],⟨areaIndex (3,4,8),true,(22599/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[9, 291, 14, 19, 30, 0, 302],⟨areaIndex (3,4,7),true,(233019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[10, 292, 15, 20, 30, 17, 23],⟨areaIndex (3,5,7),true,(57319/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[33, 12, 20, 15, 313, 306, 297],⟨areaIndex (4,5,7),true,(124019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[284, 18, 8, 310, 256, 315],⟨areaIndex (2,3,8),false,(123647/200000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 15],⟨areaIndex (0,3,4),true,(141413/200000)⟩⟩, .regular ⟨.polynomial 29,[15, 298],⟨areaIndex (0,3,5),true,(703003/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 297],⟨areaIndex (0,4,9),true,(43557/62500)⟩⟩, .regular ⟨.polynomial 30,[17, 300],⟨areaIndex (2,3,5),true,(703003/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(703003/1000000)⟩, ⟨areaIndex (0,4,9),true,(43557/62500)⟩, ⟨areaIndex (0,3,5),true,(703003/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(141413/200000)⟩, ⟨areaIndex (2,3,8),false,(123647/200000)⟩, ⟨areaIndex (4,5,7),true,(124019/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(57319/250000)⟩, ⟨areaIndex (3,4,7),true,(233019/1000000)⟩, ⟨areaIndex (3,4,8),true,(22599/100000)⟩,
   ⟨areaIndex (5,8,9),false,(24693/62500)⟩, ⟨areaIndex (0,3,8),false,(508641/1000000)⟩, ⟨areaIndex (2,7,9),true,(90001/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 0,[298, 330, 7],⟨areaIndex (0,4,7),false,(100509/200000)⟩⟩, .regular ⟨.polynomial 1,[298, 331, 7],⟨areaIndex (0,5,7),false,(22257/40000)⟩⟩,
   .regular ⟨.polynomial 32,[28, 13, 301],⟨areaIndex (2,8,9),true,(77001/200000)⟩⟩, .regular ⟨.polynomial 3,[340, 313, 6, 323, 263],⟨areaIndex (0,3,9),true,(125353/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 314, 324, 316, 264],⟨areaIndex (3,5,9),true,(51337/500000)⟩⟩, .regular ⟨.polynomial 43,[340, 29, 7, 320, 266],⟨areaIndex (0,5,8),true,(24313/200000)⟩⟩,
   .regular ⟨.polynomial 5,[325, 1, 320, 318, 267],⟨areaIndex (4,5,9),true,(102743/1000000)⟩⟩, .regular ⟨.polynomial 42,[1, 306, 22, 308, 16],⟨areaIndex (0,7,8),true,(4313/40000)⟩⟩,
   .regular ⟨.polynomial 34,[323, 307, 5, 309, 17],⟨areaIndex (2,7,8),true,(112517/1000000)⟩⟩, .regular ⟨.polynomial 9,[310, 5, 308, 11, 32, 339, 19],⟨areaIndex (5,7,9),true,(2881/15625)⟩⟩,
   .regular ⟨.polynomial 35,[16, 336, 311, 13, 28, 338, 9],⟨areaIndex (3,5,8),true,(96183/500000)⟩⟩, .regular ⟨.polynomial 11,[312, 12, 310, 339, 1, 337, 10],⟨areaIndex (5,8,9),true,(180301/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(180301/1000000)⟩, ⟨areaIndex (3,5,8),true,(96183/500000)⟩, ⟨areaIndex (5,7,9),true,(2881/15625)⟩,
   ⟨areaIndex (2,7,8),true,(112517/1000000)⟩, ⟨areaIndex (0,7,8),true,(4313/40000)⟩, ⟨areaIndex (4,5,9),true,(102743/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(24313/200000)⟩, ⟨areaIndex (3,5,9),true,(51337/500000)⟩, ⟨areaIndex (0,3,9),true,(125353/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(77001/200000)⟩, ⟨areaIndex (0,5,7),false,(22257/40000)⟩, ⟨areaIndex (0,4,7),false,(100509/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 12,[342, 326, 318, 347, 8, 26, 273],⟨areaIndex (0,7,9),true,(68151/500000)⟩⟩, .regular ⟨.polynomial 46,[348, 319, 327, 343, 25, 19, 307],⟨areaIndex (2,3,7),true,(72937/500000)⟩⟩,
   .regular ⟨.polynomial 14,[340, 4, 29, 19, 15, 315, 12],⟨areaIndex (4,8,9),true,(2223/10000)⟩⟩, .regular ⟨.polynomial 16,[18, 316, 327, 7, 343, 33, 312],⟨areaIndex (4,7,8),true,(97163/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[19, 315, 326, 8, 12, 0, 311],⟨areaIndex (3,7,8),true,(103259/1000000)⟩⟩, .regular ⟨.polynomial 23,[343, 312, 2],⟨areaIndex (0,8,9),false,(268287/500000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 10, 319],⟨areaIndex (0,5,7),true,(32239/100000)⟩⟩, .regular ⟨.polynomial 25,[11, 6, 318],⟨areaIndex (0,8,9),true,(337127/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[335, 11, 321],⟨areaIndex (2,5,7),true,(298517/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 32, 320],⟨areaIndex (2,8,9),true,(385519/1000000)⟩⟩,
   .support 44 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 4] ⟨areaIndex (0,2,9),true,(18331/100000)⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[320, 29, 4, 353, 0, 343, 337],⟨areaIndex (2,7,9),true,(45043/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(45043/250000)⟩, ⟨areaIndex (0,2,9),true,(18331/100000)⟩, ⟨areaIndex (2,8,9),true,(385519/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(298517/1000000)⟩, ⟨areaIndex (0,8,9),true,(337127/1000000)⟩, ⟨areaIndex (0,5,7),true,(32239/100000)⟩,
   ⟨areaIndex (0,8,9),false,(268287/500000)⟩, ⟨areaIndex (3,7,8),true,(103259/1000000)⟩, ⟨areaIndex (4,7,8),true,(97163/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(2223/10000)⟩, ⟨areaIndex (2,3,7),true,(72937/500000)⟩, ⟨areaIndex (0,7,9),true,(68151/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,3, true⟩,[319, 9, 4, 350, 322, 20],⟨areaIndex (0,3,8),false,(508207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[320, 10, 5, 351, 319, 18],⟨areaIndex (5,8,9),false,(394369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[24, 327, 18, 20, 29, 338, 33],⟨areaIndex (3,4,8),true,(14139/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[9, 326, 14, 19, 30, 0, 337],⟨areaIndex (3,4,7),true,(29159/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[10, 327, 15, 20, 30, 17, 23],⟨areaIndex (3,5,7),true,(229507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[33, 12, 20, 15, 348, 341, 332],⟨areaIndex (4,5,7),true,(62033/500000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 14],⟨areaIndex (0,3,4),true,(88409/125000)⟩⟩, .regular ⟨.polynomial 29,[14, 332],⟨areaIndex (0,3,5),true,(703109/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 331],⟨areaIndex (0,4,9),true,(697013/1000000)⟩⟩, .regular ⟨.polynomial 0,[331, 363, 5],⟨areaIndex (0,4,7),false,(125573/250000)⟩⟩,
   .regular ⟨.polynomial 1,[331, 364, 5],⟨areaIndex (0,5,7),false,(278097/500000)⟩⟩, .regular ⟨.polynomial 32,[26, 11, 334],⟨areaIndex (2,8,9),true,(385689/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(385689/1000000)⟩, ⟨areaIndex (0,5,7),false,(278097/500000)⟩, ⟨areaIndex (0,4,7),false,(125573/250000)⟩,
   ⟨areaIndex (0,4,9),true,(697013/1000000)⟩, ⟨areaIndex (0,3,5),true,(703109/1000000)⟩, ⟨areaIndex (0,3,4),true,(88409/125000)⟩,
   ⟨areaIndex (4,5,7),true,(62033/500000)⟩, ⟨areaIndex (3,5,7),true,(229507/1000000)⟩, ⟨areaIndex (3,4,7),true,(29159/125000)⟩,
   ⟨areaIndex (3,4,8),true,(14139/62500)⟩, ⟨areaIndex (5,8,9),false,(394369/1000000)⟩, ⟨areaIndex (0,3,8),false,(508207/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 3,[373, 346, 5, 356, 296],⟨areaIndex (0,3,9),true,(125379/1000000)⟩⟩, .regular ⟨.polynomial 43,[372, 26, 5, 352, 298],⟨areaIndex (0,5,8),true,(7603/62500)⟩⟩,
   .regular ⟨.polynomial 42,[0, 337, 18, 339, 12],⟨areaIndex (0,7,8),true,(27047/250000)⟩⟩, .regular ⟨.polynomial 34,[354, 338, 3, 340, 13],⟨areaIndex (2,7,8),true,(28221/250000)⟩⟩,
   .regular ⟨.polynomial 9,[341, 3, 339, 8, 28, 370, 15],⟨areaIndex (5,7,9),true,(46151/250000)⟩⟩, .regular ⟨.polynomial 11,[342, 8, 340, 369, 0, 367, 7],⟨areaIndex (5,8,9),true,(180451/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[372, 356, 348, 377, 5, 21, 303],⟨areaIndex (0,7,9),true,(68191/500000)⟩⟩, .regular ⟨.polynomial 46,[378, 349, 357, 373, 20, 14, 337],⟨areaIndex (2,3,7),true,(73029/500000)⟩⟩,
   .regular ⟨.polynomial 14,[370, 3, 24, 14, 11, 345, 9],⟨areaIndex (4,8,9),true,(222613/1000000)⟩⟩, .regular ⟨.polynomial 16,[14, 346, 357, 6, 373, 28, 342],⟨areaIndex (4,7,8),true,(19447/200000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 345, 356, 7, 9, 0, 341],⟨areaIndex (3,7,8),true,(20667/200000)⟩⟩, .regular ⟨.polynomial 23,[373, 342, 2],⟨areaIndex (0,8,9),false,(536261/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(536261/1000000)⟩, ⟨areaIndex (3,7,8),true,(20667/200000)⟩, ⟨areaIndex (4,7,8),true,(19447/200000)⟩,
   ⟨areaIndex (4,8,9),true,(222613/1000000)⟩, ⟨areaIndex (2,3,7),true,(73029/500000)⟩, ⟨areaIndex (0,7,9),true,(68191/500000)⟩,
   ⟨areaIndex (5,8,9),true,(180451/1000000)⟩, ⟨areaIndex (5,7,9),true,(46151/250000)⟩, ⟨areaIndex (2,7,8),true,(28221/250000)⟩,
   ⟨areaIndex (0,7,8),true,(27047/250000)⟩, ⟨areaIndex (0,5,8),true,(7603/62500)⟩, ⟨areaIndex (0,3,9),true,(125379/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 24,[13, 9, 349],⟨areaIndex (0,5,8),false,(177503/500000)⟩⟩, .regular ⟨.polynomial 25,[10, 6, 348],⟨areaIndex (0,8,9),true,(33757/100000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 10, 3],⟨areaIndex (2,3,8),true,(362277/1000000)⟩⟩, .regular ⟨.polynomial 39,[366, 11, 352],⟨areaIndex (2,5,7),true,(74721/250000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 28, 351],⟨areaIndex (2,8,9),true,(48257/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[18, 354, 14, 15, 22, 365, 25],⟨areaIndex (3,4,8),true,(22639/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[6, 353, 11, 15, 23, 0, 364],⟨areaIndex (3,4,7),true,(58363/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(58363/250000)⟩, ⟨areaIndex (3,4,8),true,(22639/100000)⟩, ⟨areaIndex (2,8,9),true,(48257/125000)⟩,
   ⟨areaIndex (2,5,7),true,(74721/250000)⟩, ⟨areaIndex (2,3,8),true,(362277/1000000)⟩, ⟨areaIndex (0,8,9),true,(33757/100000)⟩,
   ⟨areaIndex (0,5,8),false,(177503/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(88409/125000)⟩,
   ⟨areaIndex (0,3,5),true,(703109/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(697013/1000000)⟩, ⟨areaIndex (0,5,8),false,(177503/500000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,8,9),true,(33757/100000)⟩, ⟨areaIndex (2,3,8),true,(362277/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(74721/250000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,8,9),true,(48257/125000)⟩, ⟨areaIndex (3,4,7),true,(58363/250000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(180451/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RpmmmpStage1
