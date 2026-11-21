module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmmmmpmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((127549/1000000),(86483/200000)), ((21883/200000),(184133/500000)), ((85841/125000),(209359/250000)), ((208971/250000),(907/1000)), ((98169/500000),(236529/500000)), ((208971/250000),(242711/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((711711/1000000),(829113/1000000)), ((10919/25000),(16387/31250)), ((74267/250000),(277749/500000)), ((2061/5000),(603047/1000000)), ((439907/500000),(1)), ((3191/25000),(98987/500000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(98379144373/125000000000)⟩, ⟨areaIndex (3,5,7),false,(122161380729/250000000000)⟩, ⟨areaIndex (3,4,9),false,(7968991429/12500000000)⟩,
   ⟨areaIndex (2,5,9),false,(5501156633/12500000000)⟩, ⟨areaIndex (2,3,5),false,(28968766799/31250000000)⟩, ⟨areaIndex (2,3,4),false,(75805573/100000000)⟩,
   ⟨areaIndex (0,5,9),false,(168659/200000)⟩, ⟨areaIndex (0,5,7),false,(139837369467/200000000000)⟩, ⟨areaIndex (0,3,9),false,(4871/6250)⟩,
   ⟨areaIndex (0,3,7),false,(77827918621/200000000000)⟩, ⟨areaIndex (0,3,5),false,(168659/200000)⟩, ⟨areaIndex (0,2,5),false,(35310279581/50000000000)⟩,
   ⟨areaIndex (0,2,4),false,(395479975239/500000000000)⟩, ⟨areaIndex (0,2,3),false,(41492478203/50000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(63791/100000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(208971/250000)⟩,
   ⟨areaIndex (2,3,4),true,(58392717519/125000000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(68174863281/125000000000)⟩,
   ⟨areaIndex (0,4,7),true,(360449816733/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(403469/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(34307876907/100000000000)⟩, ⟨areaIndex (0,2,9),true,(56140944067/500000000000)⟩, ⟨areaIndex (0,2,7),true,(303121877947/1000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(34634182429/125000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (98379144373/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (122161380729/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (7968991429/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (5501156633/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (28968766799/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (75805573/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (168659/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (139837369467/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (4871/6250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (77827918621/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (168659/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (35310279581/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (395479975239/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (41492478203/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (63791/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (208971/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (58392717519/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (68174863281/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (360449816733/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (403469/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (34307876907/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (56140944067/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (303121877947/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (34634182429/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,7) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,3,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 2 4 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 3 5 7 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 7 2 5 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 8 2 3 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 3 0 4 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 3 4 5 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 5 0 2 3 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 7 2 3 5 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 7 3 5 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 9 0 3 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 0 2 3 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,4,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,5,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,3,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,5,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((21809/25000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,2,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,4,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (0,5,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,3,5) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,3,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,5,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,5,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,8,9) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨9,2,4,5,7⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 0 3 2 4 7 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 8 0 2 3 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 5 9 0 2 7 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 7 9 0 2 3 4

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 7 9 2 3 4 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,2,3,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,2,4,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,2,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((21809/25000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .fan (3,5,9) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 2 4 0 3 7 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 5 3 4 7 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 2 8 3 4 5 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 5 9 0 2 3 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,2,3,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,3,5,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (2,3,5,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 36, 31],⟨areaIndex (3,7,8),false,(10157/50000)⟩⟩, .regular ⟨.polynomial 1,[40, 32, 37, 34, 10],⟨areaIndex (0,4,8),true,(33627/200000)⟩⟩,
   .regular ⟨.polynomial 2,[41, 30, 39, 32, 15],⟨areaIndex (3,4,7),true,(195503/1000000)⟩⟩, .regular ⟨.polynomial 3,[41, 31, 40, 32, 16],⟨areaIndex (3,5,7),true,(81561/250000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 31, 39, 32, 17],⟨areaIndex (3,7,9),true,(54521/500000)⟩⟩, .regular ⟨.polynomial 5,[31, 1, 29, 25, 9],⟨areaIndex (4,5,7),true,(6309/50000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 25, 28, 26, 10],⟨areaIndex (4,5,9),true,(109991/500000)⟩⟩, .regular ⟨.polynomial 7,[36, 22, 30, 26, 10],⟨areaIndex (3,5,8),true,(3893/12500)⟩⟩,
   .regular ⟨.polynomial 8,[44, 24, 39, 0, 7],⟨areaIndex (0,5,8),true,(185157/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 26, 41, 4, 11],⟨areaIndex (0,7,9),true,(48631/250000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 27, 5, 3, 12],⟨areaIndex (5,7,9),true,(65341/500000)⟩⟩, .regular ⟨.polynomial 11,[37, 47, 34, 50, 36, 49, 24],⟨areaIndex (4,5,8),true,(114931/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(114931/1000000)⟩, ⟨areaIndex (5,7,9),true,(65341/500000)⟩, ⟨areaIndex (0,7,9),true,(48631/250000)⟩,
   ⟨areaIndex (0,5,8),true,(185157/1000000)⟩, ⟨areaIndex (3,5,8),true,(3893/12500)⟩, ⟨areaIndex (4,5,9),true,(109991/500000)⟩,
   ⟨areaIndex (4,5,7),true,(6309/50000)⟩, ⟨areaIndex (3,7,9),true,(54521/500000)⟩, ⟨areaIndex (3,5,7),true,(81561/250000)⟩,
   ⟨areaIndex (3,4,7),true,(195503/1000000)⟩, ⟨areaIndex (0,4,8),true,(33627/200000)⟩, ⟨areaIndex (3,7,8),false,(10157/50000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[26, 50, 27, 49, 1, 48, 20],⟨areaIndex (5,7,8),true,(12129/125000)⟩⟩, .regular ⟨.polynomial 13,[36, 3, 28, 54, 35, 44, 20],⟨areaIndex (2,8,9),true,(51651/500000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 45, 38, 50, 42, 5, 15],⟨areaIndex (0,2,8),true,(123713/500000)⟩⟩, .regular ⟨.polynomial 15,[48, 42, 32, 58, 47, 43, 20],⟨areaIndex (0,7,9),true,(196273/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 43, 33, 45, 9, 44, 21],⟨areaIndex (5,7,9),true,(18127/125000)⟩⟩, .regular ⟨.polynomial 17,[45, 51, 54, 43, 58, 37, 30],⟨areaIndex (4,5,7),true,(69097/500000)⟩⟩,
   .regular ⟨.polynomial 18,[47, 35, 40, 15, 45, 0, 18],⟨areaIndex (2,4,7),true,(184407/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 36, 34, 16, 37, 1, 19],⟨areaIndex (4,7,8),true,(27223/250000)⟩⟩,
   .regular ⟨.polynomial 20,[57, 35, 51, 39, 56, 3, 26],⟨areaIndex (3,7,8),true,(11711/100000)⟩⟩, .regular ⟨.polynomial 20,[58, 36, 52, 40, 57, 4, 20],⟨areaIndex (0,5,9),true,(243081/500000)⟩⟩,
   .regular ⟨.polynomial 21,[65, 36, 49, 53, 62, 1, 30],⟨areaIndex (2,7,8),true,(110783/1000000)⟩⟩, .regular ⟨.polynomial 22,[59, 54, 2],⟨areaIndex (0,3,7),true,(30311/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(30311/100000)⟩, ⟨areaIndex (2,7,8),true,(110783/1000000)⟩, ⟨areaIndex (0,5,9),true,(243081/500000)⟩,
   ⟨areaIndex (3,7,8),true,(11711/100000)⟩, ⟨areaIndex (4,7,8),true,(27223/250000)⟩, ⟨areaIndex (2,4,7),true,(184407/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(69097/500000)⟩, ⟨areaIndex (5,7,9),true,(18127/125000)⟩, ⟨areaIndex (0,7,9),true,(196273/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(123713/500000)⟩, ⟨areaIndex (2,8,9),true,(51651/500000)⟩, ⟨areaIndex (5,7,8),true,(12129/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[22, 55, 4],⟨areaIndex (0,4,7),true,(370027/1000000)⟩⟩, .regular ⟨.polynomial 24,[16, 56, 12],⟨areaIndex (0,5,7),true,(375189/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[54, 7, 23],⟨areaIndex (2,3,4),true,(47291/100000)⟩⟩, .regular ⟨.polynomial 26,[55, 4, 6],⟨areaIndex (2,3,8),true,(320893/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[53, 51, 16],⟨areaIndex (2,4,5),true,(300931/1000000)⟩⟩, .regular ⟨.polynomial 28,[52, 15, 44],⟨areaIndex (2,5,9),true,(144651/500000)⟩⟩,
   .regular ⟨.polynomial 29,[50],⟨areaIndex (3,5,9),false,(4871/6250)⟩⟩, .regular ⟨.polynomial 30,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 31,[3],⟨areaIndex (2,3,4),false,(699069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[46, 61, 9, 74, 46],⟨areaIndex (0,2,7),false,(21687/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[47, 62, 10, 75, 45, 44],⟨areaIndex (0,5,7),false,(174679/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[48, 63, 11, 76, 77, 3],⟨areaIndex (2,5,7),false,(443013/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(443013/1000000)⟩, ⟨areaIndex (0,5,7),false,(174679/250000)⟩, ⟨areaIndex (0,2,7),false,(21687/50000)⟩,
   ⟨areaIndex (2,3,4),false,(699069/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),false,(4871/6250)⟩,
   ⟨areaIndex (2,5,9),true,(144651/500000)⟩, ⟨areaIndex (2,4,5),true,(300931/1000000)⟩, ⟨areaIndex (2,3,8),true,(320893/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(47291/100000)⟩, ⟨areaIndex (0,5,7),true,(375189/1000000)⟩, ⟨areaIndex (0,4,7),true,(370027/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[49, 64, 12, 77, 75, 9],⟨areaIndex (3,4,7),true,(105591/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[50, 65, 13, 78, 75, 66],⟨areaIndex (3,5,7),true,(35053/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[51, 66, 14, 79, 73, 65],⟨areaIndex (3,7,9),true,(1746/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[52, 67, 15, 80, 73, 10, 59],⟨areaIndex (4,5,7),true,(42237/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,9, true⟩,[53, 68, 16, 81, 18, 10, 9],⟨areaIndex (5,7,9),false,(247197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[54, 13, 77, 26, 75, 12, 61],⟨areaIndex (4,5,8),true,(58151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[54, 67, 40, 27, 26, 63, 59],⟨areaIndex (7,8,9),true,(52571/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,4, true⟩,[52, 22, 74, 79, 82, 18],⟨areaIndex (0,4,8),true,(21303/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,5, true⟩,[53, 23, 75, 80, 82, 18],⟨areaIndex (0,5,8),true,(18609/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[54, 24, 76, 81, 80, 29],⟨areaIndex (0,8,9),true,(42553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[55, 25, 77, 82, 12, 74],⟨areaIndex (2,7,8),false,(204197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[12, 34, 78, 2, 87, 17, 68],⟨areaIndex (2,8,9),true,(24361/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(24361/200000)⟩, ⟨areaIndex (2,7,8),false,(204197/1000000)⟩, ⟨areaIndex (0,8,9),true,(42553/200000)⟩,
   ⟨areaIndex (0,5,8),true,(18609/100000)⟩, ⟨areaIndex (0,4,8),true,(21303/125000)⟩, ⟨areaIndex (7,8,9),true,(52571/500000)⟩,
   ⟨areaIndex (4,5,8),true,(58151/500000)⟩, ⟨areaIndex (5,7,9),false,(247197/1000000)⟩, ⟨areaIndex (4,5,7),true,(42237/250000)⟩,
   ⟨areaIndex (3,7,9),true,(1746/15625)⟩, ⟨areaIndex (3,5,7),true,(35053/100000)⟩, ⟨areaIndex (3,4,7),true,(105591/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[54, 63, 2, 3, 23, 8, 65],⟨areaIndex (4,7,8),true,(17839/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[17, 41, 72, 21, 17],⟨areaIndex (3,5,8),false,(493107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[52, 67, 11, 13, 79, 21, 20],⟨areaIndex (2,5,7),true,(185537/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[53, 68, 12, 14, 23, 76, 3],⟨areaIndex (2,7,8),true,(67893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[54, 69, 13, 15, 44, 10, 67],⟨areaIndex (5,7,8),true,(128949/1000000)⟩⟩, .regular ⟨.polynomial 32,[84, 1],⟨areaIndex (0,2,3),true,(183909/250000)⟩⟩,
   .regular ⟨.polynomial 33,[85, 11],⟨areaIndex (0,3,9),true,(22031/31250)⟩⟩, .regular ⟨.polynomial 34,[40, 11, 80],⟨areaIndex (0,2,4),true,(10217/20000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 87, 7],⟨areaIndex (0,4,7),true,(50767/125000)⟩⟩, .regular ⟨.polynomial 36,[12, 88, 4],⟨areaIndex (0,5,7),true,(408039/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[86, 39, 21],⟨areaIndex (2,3,4),true,(488589/1000000)⟩⟩, .regular ⟨.polynomial 38,[27, 87, 8],⟨areaIndex (3,5,7),false,(221463/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(221463/500000)⟩, ⟨areaIndex (2,3,4),true,(488589/1000000)⟩, ⟨areaIndex (0,5,7),true,(408039/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(50767/125000)⟩, ⟨areaIndex (0,2,4),true,(10217/20000)⟩, ⟨areaIndex (0,3,9),true,(22031/31250)⟩,
   ⟨areaIndex (0,2,3),true,(183909/250000)⟩, ⟨areaIndex (5,7,8),true,(128949/1000000)⟩, ⟨areaIndex (2,7,8),true,(67893/500000)⟩,
   ⟨areaIndex (2,5,7),true,(185537/500000)⟩, ⟨areaIndex (3,5,8),false,(493107/1000000)⟩, ⟨areaIndex (4,7,8),true,(17839/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[88, 8, 39],⟨areaIndex (2,3,8),true,(43237/125000)⟩⟩, .regular ⟨.polynomial 40,[86, 84, 19],⟨areaIndex (2,4,5),true,(151151/500000)⟩⟩,
   .regular ⟨.polynomial 41,[26, 10, 9],⟨areaIndex (2,5,8),false,(89139/500000)⟩⟩, .regular ⟨.polynomial 42,[86, 15, 78],⟨areaIndex (2,5,9),true,(61561/200000)⟩⟩,
   .regular ⟨.polynomial 43,[43, 25, 21],⟨areaIndex (3,8,9),true,(83499/250000)⟩⟩, .regular ⟨.polynomial 1,[104, 96, 101, 8, 74],⟨areaIndex (0,4,8),true,(179053/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[105, 94, 42, 7, 79],⟨areaIndex (3,4,7),true,(216909/1000000)⟩⟩, .regular ⟨.polynomial 4,[43, 94, 12, 95, 80],⟨areaIndex (3,7,9),true,(7061/62500)⟩⟩,
   .regular ⟨.polynomial 6,[6, 87, 4, 88, 36],⟨areaIndex (4,5,9),true,(9767/40000)⟩⟩, .regular ⟨.polynomial 44,[98, 16, 92, 31, 33],⟨areaIndex (3,5,8),true,(39611/125000)⟩⟩,
   .regular ⟨.polynomial 45,[46, 19, 12, 98, 10],⟨areaIndex (0,2,7),true,(339613/1000000)⟩⟩, .regular ⟨.polynomial 8,[107, 18, 102, 1, 70],⟨areaIndex (0,5,8),true,(204109/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(204109/1000000)⟩, ⟨areaIndex (0,2,7),true,(339613/1000000)⟩, ⟨areaIndex (3,5,8),true,(39611/125000)⟩,
   ⟨areaIndex (4,5,9),true,(9767/40000)⟩, ⟨areaIndex (3,7,9),true,(7061/62500)⟩, ⟨areaIndex (3,4,7),true,(216909/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(179053/1000000)⟩, ⟨areaIndex (3,8,9),true,(83499/250000)⟩, ⟨areaIndex (2,5,9),true,(61561/200000)⟩,
   ⟨areaIndex (2,5,8),false,(89139/500000)⟩, ⟨areaIndex (2,4,5),true,(151151/500000)⟩, ⟨areaIndex (2,3,8),true,(43237/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[11, 87, 95, 7, 22],⟨areaIndex (2,8,9),true,(128227/1000000)⟩⟩, .regular ⟨.polynomial 47,[98, 20, 96, 24, 26],⟨areaIndex (4,5,8),true,(4949/40000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 91, 95, 5, 33],⟨areaIndex (2,4,9),true,(12979/62500)⟩⟩, .regular ⟨.polynomial 49,[92, 21, 96, 114, 0, 51, 83],⟨areaIndex (2,4,7),true,(104743/500000)⟩⟩,
   .regular ⟨.polynomial 14,[105, 107, 25, 112, 104, 4, 16],⟨areaIndex (0,2,8),true,(148139/500000)⟩⟩, .regular ⟨.polynomial 16,[37, 104, 94, 106, 8, 105, 44],⟨areaIndex (5,7,9),true,(2077/12500)⟩⟩,
   .regular ⟨.polynomial 50,[24, 25, 106, 6, 54, 101, 44],⟨areaIndex (3,5,8),true,(10233/31250)⟩⟩, .regular ⟨.polynomial 51,[8, 94, 110, 15, 2, 1, 32],⟨areaIndex (0,5,9),true,(10719/20000)⟩⟩,
   .regular ⟨.polynomial 20,[56, 95, 111, 99, 116, 2, 86],⟨areaIndex (3,7,8),true,(122101/1000000)⟩⟩, .regular ⟨.polynomial 52,[27, 98, 120, 102, 25, 13, 48],⟨areaIndex (0,7,9),true,(226063/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[102, 103, 20, 14, 111, 99, 49],⟨areaIndex (5,7,9),true,(43107/250000)⟩⟩, .regular ⟨.polynomial 54,[96, 6, 119],⟨areaIndex (2,3,8),false,(110143/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(110143/250000)⟩, ⟨areaIndex (5,7,9),true,(43107/250000)⟩, ⟨areaIndex (0,7,9),true,(226063/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(122101/1000000)⟩, ⟨areaIndex (0,5,9),true,(10719/20000)⟩, ⟨areaIndex (3,5,8),true,(10233/31250)⟩,
   ⟨areaIndex (5,7,9),true,(2077/12500)⟩, ⟨areaIndex (0,2,8),true,(148139/500000)⟩, ⟨areaIndex (2,4,7),true,(104743/500000)⟩,
   ⟨areaIndex (2,4,9),true,(12979/62500)⟩, ⟨areaIndex (4,5,8),true,(4949/40000)⟩, ⟨areaIndex (2,8,9),true,(128227/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[7, 18, 109],⟨areaIndex (0,2,4),true,(568331/1000000)⟩⟩, .regular ⟨.polynomial 56,[8, 13, 22],⟨areaIndex (0,2,5),true,(322109/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[122, 117, 5],⟨areaIndex (0,3,7),true,(308101/1000000)⟩⟩, .regular ⟨.polynomial 23,[21, 118, 38],⟨areaIndex (0,4,7),true,(82953/200000)⟩⟩,
   .regular ⟨.polynomial 25,[116, 12, 21],⟨areaIndex (2,3,4),true,(103879/200000)⟩⟩, .regular ⟨.polynomial 26,[117, 37, 8],⟨areaIndex (2,3,8),true,(350887/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[115, 113, 16],⟨areaIndex (2,4,5),true,(12389/40000)⟩⟩, .regular ⟨.polynomial 28,[114, 18, 106],⟨areaIndex (2,5,9),true,(314227/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[23],⟨areaIndex (3,4,9),false,(125637/200000)⟩⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (2,3,4),false,(27611/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[107, 122, 7, 23, 107],⟨areaIndex (0,2,7),false,(428749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[108, 123, 8, 24, 10, 1],⟨areaIndex (2,4,7),false,(58589/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(58589/200000)⟩, ⟨areaIndex (0,2,7),false,(428749/1000000)⟩, ⟨areaIndex (2,3,4),false,(27611/40000)⟩,
   ⟨areaIndex (3,4,9),false,(125637/200000)⟩, ⟨areaIndex (2,5,9),true,(314227/1000000)⟩, ⟨areaIndex (2,4,5),true,(12389/40000)⟩,
   ⟨areaIndex (2,3,8),true,(350887/1000000)⟩, ⟨areaIndex (2,3,4),true,(103879/200000)⟩, ⟨areaIndex (0,4,7),true,(82953/200000)⟩,
   ⟨areaIndex (0,3,7),true,(308101/1000000)⟩, ⟨areaIndex (0,2,5),true,(322109/1000000)⟩, ⟨areaIndex (0,2,4),true,(568331/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[109, 124, 9, 25, 10, 64],⟨areaIndex (2,5,7),false,(432511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,8, false⟩,[110, 125, 10, 26, 20, 13],⟨areaIndex (2,7,8),false,(97211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[111, 126, 11, 27, 137, 9],⟨areaIndex (3,4,7),true,(46257/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[112, 127, 12, 28, 137, 128],⟨areaIndex (3,5,7),true,(355557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[113, 128, 13, 29, 45, 127],⟨areaIndex (3,7,9),true,(22707/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[114, 129, 14, 30, 135, 10, 121],⟨areaIndex (4,5,7),true,(21683/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,9, true⟩,[115, 130, 15, 31, 22, 10, 71],⟨areaIndex (5,7,9),false,(14121/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,4, true⟩,[116, 13, 139, 26, 18, 142],⟨areaIndex (0,4,8),true,(9309/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[116, 129, 0, 27, 22, 125, 121],⟨areaIndex (7,8,9),true,(21729/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[114, 24, 136, 141, 50, 23],⟨areaIndex (0,8,9),true,(222511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[112, 121, 0, 34, 18, 4, 123],⟨areaIndex (4,7,8),true,(29943/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[75, 28, 130, 17, 134, 15],⟨areaIndex (2,8,9),true,(131099/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(131099/1000000)⟩, ⟨areaIndex (4,7,8),true,(29943/200000)⟩, ⟨areaIndex (0,8,9),true,(222511/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(21729/200000)⟩, ⟨areaIndex (0,4,8),true,(9309/50000)⟩, ⟨areaIndex (5,7,9),false,(14121/62500)⟩,
   ⟨areaIndex (4,5,7),true,(21683/125000)⟩, ⟨areaIndex (3,7,9),true,(22707/200000)⟩, ⟨areaIndex (3,5,7),true,(355557/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(46257/200000)⟩, ⟨areaIndex (2,7,8),false,(97211/500000)⟩, ⟨areaIndex (2,5,7),false,(432511/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[76, 29, 131, 18, 76],⟨areaIndex (3,5,8),false,(463113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[12, 56, 57, 132, 18, 7],⟨areaIndex (4,5,8),true,(3241/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[17, 127, 9, 11, 139, 19, 18],⟨areaIndex (2,5,7),true,(194639/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[18, 128, 10, 12, 21, 136, 3],⟨areaIndex (2,7,8),true,(72603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[19, 129, 11, 13, 33, 2, 127],⟨areaIndex (5,7,8),true,(33583/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,9, false⟩,[82, 30, 12, 13, 58, 33],⟨areaIndex (0,7,9),true,(4681/20000)⟩⟩,
   .regular ⟨.polynomial 32,[145, 2],⟨areaIndex (0,2,3),true,(23283/31250)⟩⟩, .regular ⟨.polynomial 36,[43, 146, 2],⟨areaIndex (0,5,7),true,(431441/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[144, 40, 17],⟨areaIndex (2,3,4),true,(533771/1000000)⟩⟩, .regular ⟨.polynomial 38,[145, 6, 17],⟨areaIndex (2,3,5),true,(167567/200000)⟩⟩,
   .regular ⟨.polynomial 38,[86, 146, 7],⟨areaIndex (3,5,7),false,(212361/500000)⟩⟩, .regular ⟨.polynomial 39,[147, 7, 38],⟨areaIndex (2,3,8),true,(360307/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(360307/1000000)⟩, ⟨areaIndex (3,5,7),false,(212361/500000)⟩, ⟨areaIndex (2,3,5),true,(167567/200000)⟩,
   ⟨areaIndex (2,3,4),true,(533771/1000000)⟩, ⟨areaIndex (0,5,7),true,(431441/1000000)⟩, ⟨areaIndex (0,2,3),true,(23283/31250)⟩,
   ⟨areaIndex (0,7,9),true,(4681/20000)⟩, ⟨areaIndex (5,7,8),true,(33583/250000)⟩, ⟨areaIndex (2,7,8),true,(72603/500000)⟩,
   ⟨areaIndex (2,5,7),true,(194639/500000)⟩, ⟨areaIndex (4,5,8),true,(3241/25000)⟩, ⟨areaIndex (3,5,8),false,(463113/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[145, 143, 10],⟨areaIndex (2,4,5),true,(7891/25000)⟩⟩, .regular ⟨.polynomial 41,[24, 9, 8],⟨areaIndex (2,5,8),false,(152973/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[145, 14, 137],⟨areaIndex (2,5,9),true,(317099/1000000)⟩⟩, .regular ⟨.polynomial 58,[23, 22, 40],⟨areaIndex (3,5,9),true,(8019/12500)⟩⟩,
   .regular ⟨.polynomial 43,[43, 23, 19],⟨areaIndex (3,8,9),true,(344281/1000000)⟩⟩, .regular ⟨.polynomial 45,[38, 14, 9, 153, 6],⟨areaIndex (0,2,7),true,(18843/50000)⟩⟩,
   .regular ⟨.polynomial 45,[39, 15, 10, 154, 31],⟨areaIndex (3,5,7),true,(9333/25000)⟩⟩, .regular ⟨.polynomial 59,[40, 148, 13, 155, 32],⟨areaIndex (3,7,9),true,(58799/500000)⟩⟩,
   .regular ⟨.polynomial 60,[17, 145, 149, 26, 25],⟨areaIndex (2,4,7),true,(57909/250000)⟩⟩, .regular ⟨.polynomial 60,[18, 146, 150, 27, 33],⟨areaIndex (5,7,9),true,(178651/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[3, 147, 2, 28, 27],⟨areaIndex (3,4,7),true,(243953/1000000)⟩⟩, .regular ⟨.polynomial 62,[54, 18, 162, 154, 33],⟨areaIndex (0,5,8),true,(249193/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(249193/1000000)⟩, ⟨areaIndex (3,4,7),true,(243953/1000000)⟩, ⟨areaIndex (5,7,9),true,(178651/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(57909/250000)⟩, ⟨areaIndex (3,7,9),true,(58799/500000)⟩, ⟨areaIndex (3,5,7),true,(9333/25000)⟩,
   ⟨areaIndex (0,2,7),true,(18843/50000)⟩, ⟨areaIndex (3,8,9),true,(344281/1000000)⟩, ⟨areaIndex (3,5,9),true,(8019/12500)⟩,
   ⟨areaIndex (2,5,9),true,(317099/1000000)⟩, ⟨areaIndex (2,5,8),false,(152973/1000000)⟩, ⟨areaIndex (2,4,5),true,(7891/25000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[12, 147, 155, 7, 23],⟨areaIndex (2,8,9),true,(141491/1000000)⟩⟩, .regular ⟨.polynomial 47,[158, 20, 156, 26, 35],⟨areaIndex (4,5,8),true,(135871/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 165, 23, 170, 162, 2, 15],⟨areaIndex (0,2,8),true,(323261/1000000)⟩⟩, .regular ⟨.polynomial 63,[48, 160, 166, 18, 171, 6, 147],⟨areaIndex (3,7,8),true,(126221/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[5, 13, 153, 18, 8, 15, 39],⟨areaIndex (3,4,9),true,(444831/1000000)⟩⟩, .regular ⟨.polynomial 65,[157, 4, 13, 162, 0, 160, 53],⟨areaIndex (4,5,9),true,(16199/62500)⟩⟩,
   .regular ⟨.polynomial 66,[23, 8, 166, 58, 51, 15, 43],⟨areaIndex (3,5,9),true,(654571/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 154, 170, 16, 4, 9, 41],⟨areaIndex (0,5,9),true,(628987/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[153, 14, 168],⟨areaIndex (0,3,7),false,(35999/100000)⟩⟩, .regular ⟨.polynomial 54,[154, 6, 177],⟨areaIndex (2,3,8),false,(413589/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[7, 10, 20],⟨areaIndex (0,2,5),true,(419481/1000000)⟩⟩, .regular ⟨.polynomial 68,[151, 3, 4],⟨areaIndex (0,3,5),true,(252099/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(252099/500000)⟩, ⟨areaIndex (0,2,5),true,(419481/1000000)⟩, ⟨areaIndex (2,3,8),false,(413589/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(35999/100000)⟩, ⟨areaIndex (0,5,9),true,(628987/1000000)⟩, ⟨areaIndex (3,5,9),true,(654571/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(16199/62500)⟩, ⟨areaIndex (3,4,9),true,(444831/1000000)⟩, ⟨areaIndex (3,7,8),true,(126221/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(323261/1000000)⟩, ⟨areaIndex (4,5,8),true,(135871/1000000)⟩, ⟨areaIndex (2,8,9),true,(141491/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 22,[180, 175, 8],⟨areaIndex (0,3,7),true,(312221/1000000)⟩⟩, .regular ⟨.polynomial 24,[13, 176, 32],⟨areaIndex (0,5,7),true,(19061/40000)⟩⟩,
   .regular ⟨.polynomial 25,[174, 17, 15],⟨areaIndex (2,3,4),true,(568589/1000000)⟩⟩, .regular ⟨.polynomial 69,[175, 36, 20],⟨areaIndex (2,3,5),true,(427799/500000)⟩⟩,
   .regular ⟨.polynomial 27,[173, 171, 14],⟨areaIndex (2,4,5),true,(321871/1000000)⟩⟩, .regular ⟨.polynomial 28,[172, 16, 164],⟨areaIndex (2,5,9),true,(327491/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[12],⟨areaIndex (3,4,9),false,(76647/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[164, 179, 6, 25, 164],⟨areaIndex (0,2,7),false,(424629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[165, 180, 7, 26, 9, 120],⟨areaIndex (2,5,7),false,(52137/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,8, false⟩,[166, 181, 8, 27, 18, 11],⟨areaIndex (2,7,8),false,(43851/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[167, 182, 9, 28, 193, 7],⟨areaIndex (3,4,7),true,(252373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[168, 183, 10, 29, 11, 7],⟨areaIndex (3,5,7),true,(378413/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(378413/1000000)⟩, ⟨areaIndex (3,4,7),true,(252373/1000000)⟩, ⟨areaIndex (2,7,8),false,(43851/250000)⟩,
   ⟨areaIndex (2,5,7),false,(52137/125000)⟩, ⟨areaIndex (0,2,7),false,(424629/1000000)⟩, ⟨areaIndex (3,4,9),false,(76647/125000)⟩,
   ⟨areaIndex (2,5,9),true,(327491/1000000)⟩, ⟨areaIndex (2,4,5),true,(321871/1000000)⟩, ⟨areaIndex (2,3,5),true,(427799/500000)⟩,
   ⟨areaIndex (2,3,4),true,(568589/1000000)⟩, ⟨areaIndex (0,5,7),true,(19061/40000)⟩, ⟨areaIndex (0,3,7),true,(312221/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[169, 184, 11, 30, 190, 7, 176],⟨areaIndex (4,5,7),true,(179109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,5, true⟩,[16, 21, 188, 193, 13, 11],⟨areaIndex (0,5,8),true,(3167/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 45, 46, 181, 10, 2],⟨areaIndex (3,5,8),true,(89983/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[6, 46, 47, 182, 10, 2],⟨areaIndex (4,5,8),true,(143599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[9, 177, 32, 5, 12, 11, 10],⟨areaIndex (2,5,7),true,(202567/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[10, 178, 33, 6, 2, 1, 176],⟨areaIndex (5,7,8),true,(143189/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 193, 0],⟨areaIndex (0,5,7),true,(489549/1000000)⟩⟩, .regular ⟨.polynomial 38,[131, 191, 2],⟨areaIndex (3,5,7),false,(204433/500000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 3, 1, 192, 0],⟨areaIndex (0,2,7),true,(420723/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 1, 20, 4, 193],⟨areaIndex (0,5,7),false,(506721/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[1, 4, 197, 5, 12],⟨areaIndex (0,5,7),true,(34891/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(34891/62500)⟩, ⟨areaIndex (0,5,7),false,(506721/1000000)⟩, ⟨areaIndex (0,2,7),true,(420723/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(204433/500000)⟩, ⟨areaIndex (0,5,7),true,(489549/1000000)⟩, ⟨areaIndex (5,7,8),true,(143189/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(202567/500000)⟩, ⟨areaIndex (4,5,8),true,(143599/1000000)⟩, ⟨areaIndex (3,5,8),true,(89983/250000)⟩,
   ⟨areaIndex (0,5,8),true,(3167/12500)⟩, ⟨areaIndex (4,5,7),true,(179109/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,5,7)) (low := (34891/62500))
    (high := (506721/1000000)) hb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpmmpStage1
