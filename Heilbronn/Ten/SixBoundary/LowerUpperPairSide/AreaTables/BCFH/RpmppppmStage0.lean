module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmppppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(90317/200000)), ((347/500),(881577/1000000)), ((140319/250000),(907/1000)), ((347/500),(881577/1000000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((71093/250000),(6337/10000)), ((338381/1000000),(159953/250000)), ((147643/500000),(27539/50000)), ((144527/250000),(879539/1000000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) true,
   Bracket.fact (1,4,7) true, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (0,3,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (0,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,5,8),false,(24238092843/50000000000)⟩,
   ⟨areaIndex (0,3,8),false,(314666460441/500000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(286898189/500000000)⟩,
   ⟨areaIndex (0,2,8),false,(5747898689/7812500000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(835827777/1000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(139959699921/200000000000)⟩, ⟨areaIndex (1,3,4),true,(4950383/31250000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(39458519829/200000000000)⟩, ⟨areaIndex (1,2,4),true,(48483/200000)⟩, ⟨areaIndex (1,2,3),true,(6803086077/50000000000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,5),true,(176228461/500000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(213101811/500000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(33303629407/200000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (467729/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (24238092843/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (314666460441/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (286898189/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (5747898689/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (835827777/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (139959699921/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (4950383/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (39458519829/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (48483/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true true
      [((-1),[2, 3]), ((1),[1, 3])] (6803086077/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (176228461/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (213101811/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (33303629407/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 3 1 2 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 4 2 3 5 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 7 1 4 5 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 8 0 3 4 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 9 1 4 5 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 8 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (3,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (4,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,1,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,3,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,4,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (3,5,9) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (4,5,7) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 7 0 3 5 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 3 5 1 2 4 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation34 : Relation := .six 1 8 0 2 3 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 30, 16],⟨areaIndex (1,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[48, 42, 47, 43, 9],⟨areaIndex (0,2,7),true,(4539/25000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 19, 35, 28, 3],⟨areaIndex (1,3,9),true,(110151/1000000)⟩⟩, .regular ⟨.polynomial 3,[40, 19, 33, 28, 5],⟨areaIndex (2,4,8),true,(30651/125000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 22, 47, 27, 5],⟨areaIndex (0,5,8),true,(9681/40000)⟩⟩, .regular ⟨.polynomial 5,[41, 21, 37, 28, 5],⟨areaIndex (1,5,8),true,(3757/15625)⟩⟩,
   .regular ⟨.polynomial 6,[31, 24, 29, 27, 7],⟨areaIndex (4,5,8),true,(24183/250000)⟩⟩, .regular ⟨.polynomial 7,[29, 57, 36, 54, 42, 49, 13],⟨areaIndex (1,2,7),true,(128819/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 38, 26, 45, 31, 42, 10],⟨areaIndex (2,3,8),true,(295343/1000000)⟩⟩, .regular ⟨.polynomial 9,[41, 31, 2, 1, 39, 33, 8],⟨areaIndex (2,4,7),true,(20203/100000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 32, 51, 1, 52, 6, 19],⟨areaIndex (3,4,7),true,(20719/200000)⟩⟩, .regular ⟨.polynomial 11,[4, 8, 5, 30, 41, 28, 13],⟨areaIndex (3,8,9),true,(125749/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(125749/1000000)⟩, ⟨areaIndex (3,4,7),true,(20719/200000)⟩, ⟨areaIndex (2,4,7),true,(20203/100000)⟩,
   ⟨areaIndex (2,3,8),true,(295343/1000000)⟩, ⟨areaIndex (1,2,7),true,(128819/1000000)⟩, ⟨areaIndex (4,5,8),true,(24183/250000)⟩,
   ⟨areaIndex (1,5,8),true,(3757/15625)⟩, ⟨areaIndex (0,5,8),true,(9681/40000)⟩, ⟨areaIndex (2,4,8),true,(30651/125000)⟩,
   ⟨areaIndex (1,3,9),true,(110151/1000000)⟩, ⟨areaIndex (0,2,7),true,(4539/25000)⟩, ⟨areaIndex (1,5,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 26, 33, 34, 39, 27, 12],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 13,[55, 54, 2],⟨areaIndex (0,3,4),true,(57919/200000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 9, 32],⟨areaIndex (0,3,8),false,(68139/125000)⟩⟩, .regular ⟨.polynomial 15,[57, 54, 2],⟨areaIndex (0,3,8),true,(56303/200000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 11, 9],⟨areaIndex (0,4,5),true,(431757/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 46, 39],⟨areaIndex (1,2,8),true,(314819/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[36, 6, 31],⟨areaIndex (3,5,9),true,(311749/1000000)⟩⟩, .regular ⟨.polynomial 19,[12, 34, 33],⟨areaIndex (4,5,7),true,(70683/250000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (0,2,5),true,(431757/1000000)⟩⟩, .regular ⟨.polynomial 21,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[31, 44, 61, 20, 8, 50, 42],⟨areaIndex (3,4,7),true,(15133/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[30, 41, 18, 7, 35, 33],⟨areaIndex (0,2,8),false,(145669/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(145669/200000)⟩, ⟨areaIndex (3,4,7),true,(15133/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(431757/1000000)⟩, ⟨areaIndex (4,5,7),true,(70683/250000)⟩, ⟨areaIndex (3,5,9),true,(311749/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(314819/1000000)⟩, ⟨areaIndex (0,4,5),true,(431757/1000000)⟩, ⟨areaIndex (0,3,8),true,(56303/200000)⟩,
   ⟨areaIndex (0,3,8),false,(68139/125000)⟩, ⟨areaIndex (0,3,4),true,(57919/200000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[9, 11, 63, 66, 75, 62, 6],⟨areaIndex (1,2,7),true,(13819/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[27, 18, 19, 55, 63, 53, 52],⟨areaIndex (2,3,8),true,(75629/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[28, 19, 20, 56, 23, 45, 7],⟨areaIndex (3,8,9),true,(164111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[5, 45, 50, 1, 74, 34],⟨areaIndex (0,3,8),false,(237727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[6, 46, 51, 2, 7, 71],⟨areaIndex (0,5,8),true,(1031/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[7, 47, 52, 3, 67, 32],⟨areaIndex (1,3,8),false,(142527/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[8, 48, 53, 4, 55, 51],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[31, 11, 55, 21, 82, 80, 79],⟨areaIndex (0,1,7),true,(112621/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 19],⟨areaIndex (2,3,5),true,(139073/200000)⟩⟩, .regular ⟨.polynomial 23,[1, 74, 64],⟨areaIndex (0,1,4),true,(298621/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[76, 75, 11],⟨areaIndex (0,3,4),true,(38383/125000)⟩⟩, .regular ⟨.polynomial 25,[75, 6, 4],⟨areaIndex (0,4,5),true,(450517/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(450517/1000000)⟩, ⟨areaIndex (0,3,4),true,(38383/125000)⟩, ⟨areaIndex (0,1,4),true,(298621/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(139073/200000)⟩, ⟨areaIndex (0,1,7),true,(112621/1000000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(142527/250000)⟩, ⟨areaIndex (0,5,8),true,(1031/4000)⟩, ⟨areaIndex (0,3,8),false,(237727/500000)⟩,
   ⟨areaIndex (3,8,9),true,(164111/1000000)⟩, ⟨areaIndex (2,3,8),true,(75629/250000)⟩, ⟨areaIndex (1,2,7),true,(13819/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 26,[11, 65, 58],⟨areaIndex (1,2,8),true,(32419/100000)⟩⟩, .regular ⟨.polynomial 0,[39, 67, 6],⟨areaIndex (1,5,8),false,(50281/100000)⟩⟩,
   .regular ⟨.polynomial 27,[56, 11, 51],⟨areaIndex (3,5,9),true,(350111/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 54, 53],⟨areaIndex (4,5,7),true,(285767/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[91, 5, 6, 87, 51],⟨areaIndex (0,1,3),true,(176763/1000000)⟩⟩, .regular ⟨.polynomial 30,[92, 64, 20, 4, 17],⟨areaIndex (1,2,5),true,(227801/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[80, 3, 75, 68, 20],⟨areaIndex (1,3,9),true,(4971/40000)⟩⟩, .regular ⟨.polynomial 5,[1, 12, 75, 66, 43],⟨areaIndex (1,5,8),true,(49083/200000)⟩⟩,
   .regular ⟨.polynomial 7,[66, 3, 73, 91, 7, 86, 16],⟨areaIndex (1,2,7),true,(90677/500000)⟩⟩, .regular ⟨.polynomial 31,[88, 67, 63, 43, 29, 69, 50],⟨areaIndex (2,3,7),true,(221981/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[78, 68, 15, 1, 76, 70, 8],⟨areaIndex (2,4,7),true,(4319/20000)⟩⟩, .regular ⟨.polynomial 32,[84, 65, 77, 14, 10, 68, 50],⟨areaIndex (2,4,8),true,(4983/20000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(4983/20000)⟩, ⟨areaIndex (2,4,7),true,(4319/20000)⟩, ⟨areaIndex (2,3,7),true,(221981/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(90677/500000)⟩, ⟨areaIndex (1,5,8),true,(49083/200000)⟩, ⟨areaIndex (1,3,9),true,(4971/40000)⟩,
   ⟨areaIndex (1,2,5),true,(227801/1000000)⟩, ⟨areaIndex (0,1,3),true,(176763/1000000)⟩, ⟨areaIndex (4,5,7),true,(285767/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(350111/1000000)⟩, ⟨areaIndex (1,5,8),false,(50281/100000)⟩, ⟨areaIndex (1,2,8),true,(32419/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 12,[76, 62, 69, 70, 15, 63, 48],⟨areaIndex (3,7,8),true,(95659/1000000)⟩⟩, .regular ⟨.polynomial 15,[91, 88, 0],⟨areaIndex (0,3,8),true,(281659/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 79, 72],⟨areaIndex (1,2,8),true,(183677/500000)⟩⟩, .support 33 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [0, 21] ⟨areaIndex (1,2,3),true,(162631/1000000)⟩,
   .regular ⟨.polynomial 20,[16],⟨areaIndex (0,2,5),true,(450517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[29, 75, 92, 51, 18, 81, 73],⟨areaIndex (3,4,7),true,(123579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[61, 72, 25, 4, 66, 64],⟨areaIndex (0,2,8),false,(145667/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[57, 24, 11, 85, 3, 83, 22],⟨areaIndex (2,3,8),true,(61203/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[58, 25, 12, 86, 13, 75, 17],⟨areaIndex (3,8,9),true,(177909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[35, 75, 80, 1, 4, 100],⟨areaIndex (0,5,8),true,(259673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[36, 76, 81, 2, 6, 61],⟨areaIndex (1,3,8),false,(70923/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[59, 19, 83, 12, 110, 25, 107],⟨areaIndex (0,1,7),true,(114691/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(114691/1000000)⟩, ⟨areaIndex (1,3,8),false,(70923/125000)⟩, ⟨areaIndex (0,5,8),true,(259673/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(177909/1000000)⟩, ⟨areaIndex (2,3,8),true,(61203/200000)⟩, ⟨areaIndex (0,2,8),false,(145667/200000)⟩,
   ⟨areaIndex (3,4,7),true,(123579/1000000)⟩, ⟨areaIndex (0,2,5),true,(450517/1000000)⟩, ⟨areaIndex (1,2,3),true,(162631/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(183677/500000)⟩, ⟨areaIndex (0,3,8),true,(281659/1000000)⟩, ⟨areaIndex (3,7,8),true,(95659/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[60, 29, 83, 12, 111, 26, 108],⟨areaIndex (0,1,8),true,(79037/500000)⟩⟩, .regular ⟨.polynomial 22,[83, 12],⟨areaIndex (2,3,5),true,(695509/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 103, 93],⟨areaIndex (0,1,4),true,(300691/1000000)⟩⟩, .regular ⟨.polynomial 24,[105, 104, 9],⟨areaIndex (0,3,4),true,(309579/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[104, 6, 33],⟨areaIndex (0,4,5),true,(11311/25000)⟩⟩, .regular ⟨.polynomial 27,[83, 8, 78],⟨areaIndex (3,5,9),true,(363909/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[117, 2, 3, 113, 77],⟨areaIndex (0,1,3),true,(178029/1000000)⟩⟩, .regular ⟨.polynomial 30,[118, 90, 14, 16, 12],⟨areaIndex (1,2,5),true,(131427/500000)⟩⟩,
   .regular ⟨.polynomial 2,[16, 2, 101, 94, 46],⟨areaIndex (1,3,9),true,(27401/200000)⟩⟩, .regular ⟨.polynomial 5,[1, 38, 101, 92, 69],⟨areaIndex (1,5,8),true,(124691/500000)⟩⟩,
   .regular ⟨.polynomial 7,[92, 3, 99, 117, 19, 112, 42],⟨areaIndex (1,2,7),true,(47511/250000)⟩⟩, .regular ⟨.polynomial 34,[118, 100, 25, 10, 113, 20, 12],⟨areaIndex (0,2,7),true,(47979/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(47979/250000)⟩, ⟨areaIndex (1,2,7),true,(47511/250000)⟩, ⟨areaIndex (1,5,8),true,(124691/500000)⟩,
   ⟨areaIndex (1,3,9),true,(27401/200000)⟩, ⟨areaIndex (1,2,5),true,(131427/500000)⟩, ⟨areaIndex (0,1,3),true,(178029/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(363909/1000000)⟩, ⟨areaIndex (0,4,5),true,(11311/25000)⟩, ⟨areaIndex (0,3,4),true,(309579/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(300691/1000000)⟩, ⟨areaIndex (2,3,5),true,(695509/1000000)⟩, ⟨areaIndex (0,1,8),true,(79037/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 31,[115, 94, 90, 0, 22, 96, 77],⟨areaIndex (2,3,7),true,(44799/200000)⟩⟩, .regular ⟨.polynomial 9,[105, 95, 42, 2, 103, 97, 35],⟨areaIndex (2,4,7),true,(108837/500000)⟩⟩,
   .regular ⟨.polynomial 32,[111, 92, 104, 12, 23, 95, 77],⟨areaIndex (2,4,8),true,(63311/250000)⟩⟩, .regular ⟨.polynomial 12,[103, 89, 96, 97, 13, 90, 75],⟨areaIndex (3,7,8),true,(47837/500000)⟩⟩,
   .regular ⟨.polynomial 15,[118, 115, 0],⟨areaIndex (0,3,8),true,(140837/500000)⟩⟩, .regular ⟨.polynomial 17,[6, 106, 99],⟨areaIndex (1,2,8),true,(94011/250000)⟩⟩,
   .support 33 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [0, 19] ⟨areaIndex (1,2,3),true,(167479/1000000)⟩, .regular ⟨.polynomial 20,[14],⟨areaIndex (0,2,5),true,(11311/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[25, 102, 119, 8, 16, 108, 100],⟨areaIndex (3,4,7),true,(1239/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[88, 99, 23, 4, 93, 91],⟨areaIndex (0,2,8),false,(364167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[84, 51, 12, 112, 3, 110, 20],⟨areaIndex (2,3,8),true,(306609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[85, 52, 13, 113, 14, 102, 17],⟨areaIndex (3,8,9),true,(45929/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(45929/250000)⟩, ⟨areaIndex (2,3,8),true,(306609/1000000)⟩, ⟨areaIndex (0,2,8),false,(364167/500000)⟩,
   ⟨areaIndex (3,4,7),true,(1239/10000)⟩, ⟨areaIndex (0,2,5),true,(11311/25000)⟩, ⟨areaIndex (1,2,3),true,(167479/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(94011/250000)⟩, ⟨areaIndex (0,3,8),true,(140837/500000)⟩, ⟨areaIndex (3,7,8),true,(47837/500000)⟩,
   ⟨areaIndex (2,4,8),true,(63311/250000)⟩, ⟨areaIndex (2,4,7),true,(108837/500000)⟩, ⟨areaIndex (2,3,7),true,(44799/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[62, 102, 107, 1, 4, 127],⟨areaIndex (0,5,8),true,(25987/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[63, 103, 108, 2, 6, 88],⟨areaIndex (1,3,8),false,(283443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[86, 46, 110, 12, 137, 23, 134],⟨areaIndex (0,1,7),true,(114909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[87, 56, 110, 12, 138, 24, 135],⟨areaIndex (0,1,8),true,(158729/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[110, 12],⟨areaIndex (2,3,5),true,(173881/250000)⟩⟩, .regular ⟨.polynomial 23,[2, 130, 120],⟨areaIndex (0,1,4),true,(300909/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[132, 131, 9],⟨areaIndex (0,3,4),true,(3099/10000)⟩⟩, .regular ⟨.polynomial 25,[131, 6, 60],⟨areaIndex (0,4,5),true,(452637/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[110, 8, 105],⟨areaIndex (3,5,9),true,(92429/250000)⟩⟩, .regular ⟨.polynomial 29,[144, 2, 3, 140, 104],⟨areaIndex (0,1,3),true,(22271/125000)⟩⟩,
   .regular ⟨.polynomial 30,[145, 117, 14, 16, 12],⟨areaIndex (1,2,5),true,(269223/1000000)⟩⟩, .regular ⟨.polynomial 2,[16, 2, 128, 121, 73],⟨areaIndex (1,3,9),true,(140023/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(140023/1000000)⟩, ⟨areaIndex (1,2,5),true,(269223/1000000)⟩, ⟨areaIndex (0,1,3),true,(22271/125000)⟩,
   ⟨areaIndex (3,5,9),true,(92429/250000)⟩, ⟨areaIndex (0,4,5),true,(452637/1000000)⟩, ⟨areaIndex (0,3,4),true,(3099/10000)⟩,
   ⟨areaIndex (0,1,4),true,(300909/1000000)⟩, ⟨areaIndex (2,3,5),true,(173881/250000)⟩, ⟨areaIndex (0,1,8),true,(158729/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(114909/1000000)⟩, ⟨areaIndex (1,3,8),false,(283443/500000)⟩, ⟨areaIndex (0,5,8),true,(25987/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 5,[1, 65, 128, 119, 96],⟨areaIndex (1,5,8),true,(250103/1000000)⟩⟩, .regular ⟨.polynomial 7,[119, 3, 126, 144, 19, 139, 69],⟨areaIndex (1,2,7),true,(191771/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[145, 127, 25, 10, 140, 20, 12],⟨areaIndex (0,2,7),true,(194331/1000000)⟩⟩, .regular ⟨.polynomial 31,[142, 121, 117, 0, 22, 123, 104],⟨areaIndex (2,3,7),true,(224461/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[132, 122, 69, 2, 130, 124, 62],⟨areaIndex (2,4,7),true,(218017/1000000)⟩⟩, .regular ⟨.polynomial 32,[138, 119, 131, 12, 23, 122, 104],⟨areaIndex (2,4,8),true,(50813/200000)⟩⟩,
   .regular ⟨.polynomial 12,[130, 116, 123, 124, 13, 117, 102],⟨areaIndex (3,7,8),true,(23919/250000)⟩⟩, .regular ⟨.polynomial 17,[5, 132, 125],⟨areaIndex (1,2,8),true,(377771/1000000)⟩⟩,
   .support 33 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [0, 18] ⟨areaIndex (1,2,3),true,(10527/62500)⟩, .regular ⟨.polynomial 20,[13],⟨areaIndex (0,2,5),true,(452637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[24, 128, 145, 7, 15, 134, 126],⟨areaIndex (3,4,7),true,(123941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[109, 76, 10, 137, 2, 135, 18],⟨areaIndex (2,3,8),true,(153361/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(153361/500000)⟩, ⟨areaIndex (3,4,7),true,(123941/1000000)⟩, ⟨areaIndex (0,2,5),true,(452637/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(10527/62500)⟩, ⟨areaIndex (1,2,8),true,(377771/1000000)⟩, ⟨areaIndex (3,7,8),true,(23919/250000)⟩,
   ⟨areaIndex (2,4,8),true,(50813/200000)⟩, ⟨areaIndex (2,4,7),true,(218017/1000000)⟩, ⟨areaIndex (2,3,7),true,(224461/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(194331/1000000)⟩, ⟨areaIndex (1,2,7),true,(191771/1000000)⟩, ⟨areaIndex (1,5,8),true,(250103/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[110, 77, 11, 138, 12, 127, 15],⟨areaIndex (3,8,9),true,(23237/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[87, 127, 132, 1, 3, 152],⟨areaIndex (0,5,8),true,(259891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[88, 128, 133, 2, 5, 113],⟨areaIndex (1,3,8),false,(566789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[111, 71, 135, 10, 162, 21, 159],⟨areaIndex (0,1,7),true,(28733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[112, 81, 135, 10, 163, 22, 160],⟨areaIndex (0,1,8),true,(79399/500000)⟩⟩, .regular ⟨.polynomial 22,[135, 10],⟨areaIndex (2,3,5),true,(347763/500000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 155, 145],⟨areaIndex (0,1,4),true,(75233/250000)⟩⟩, .regular ⟨.polynomial 24,[157, 156, 8],⟨areaIndex (0,3,4),true,(309941/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[156, 6, 85],⟨areaIndex (0,4,5),true,(226329/500000)⟩⟩, .regular ⟨.polynomial 27,[135, 8, 130],⟨areaIndex (3,5,9),true,(46487/125000)⟩⟩,
   .regular ⟨.polynomial 29,[169, 2, 3, 165, 129],⟨areaIndex (0,1,3),true,(178183/1000000)⟩⟩, .regular ⟨.polynomial 30,[170, 142, 13, 15, 37],⟨areaIndex (1,2,5),true,(135199/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(135199/500000)⟩, ⟨areaIndex (0,1,3),true,(178183/1000000)⟩, ⟨areaIndex (3,5,9),true,(46487/125000)⟩,
   ⟨areaIndex (0,4,5),true,(226329/500000)⟩, ⟨areaIndex (0,3,4),true,(309941/1000000)⟩, ⟨areaIndex (0,1,4),true,(75233/250000)⟩,
   ⟨areaIndex (2,3,5),true,(347763/500000)⟩, ⟨areaIndex (0,1,8),true,(79399/500000)⟩, ⟨areaIndex (0,1,7),true,(28733/250000)⟩,
   ⟨areaIndex (1,3,8),false,(566789/1000000)⟩, ⟨areaIndex (0,5,8),true,(259891/1000000)⟩, ⟨areaIndex (3,8,9),true,(23237/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 2,[15, 2, 153, 146, 98],⟨areaIndex (1,3,9),true,(8801/62500)⟩⟩, .regular ⟨.polynomial 5,[1, 90, 153, 144, 121],⟨areaIndex (1,5,8),true,(62559/250000)⟩⟩,
   .regular ⟨.polynomial 7,[144, 3, 151, 169, 18, 164, 94],⟨areaIndex (1,2,7),true,(12007/62500)⟩⟩, .regular ⟨.polynomial 34,[170, 152, 23, 10, 165, 19, 12],⟨areaIndex (0,2,7),true,(38961/200000)⟩⟩,
   .regular ⟨.polynomial 9,[156, 146, 93, 1, 154, 148, 86],⟨areaIndex (2,4,7),true,(43617/200000)⟩⟩, .regular ⟨.polynomial 17,[2, 154, 147],⟨areaIndex (1,2,8),true,(5908/15625)⟩⟩,
   .support 33 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [0, 15] ⟨areaIndex (1,2,3),true,(8431/50000)⟩, .regular ⟨.polynomial 20,[10],⟨areaIndex (0,2,5),true,(226329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[46, 150, 167, 4, 12, 156, 148],⟨areaIndex (3,4,7),true,(123947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[131, 98, 7, 159, 2, 157, 15],⟨areaIndex (2,3,8),true,(38343/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[132, 99, 8, 160, 9, 149, 12],⟨areaIndex (3,8,9),true,(7467/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[109, 149, 154, 1, 3, 174],⟨areaIndex (0,5,8),true,(259893/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(259893/1000000)⟩, ⟨areaIndex (3,8,9),true,(7467/40000)⟩, ⟨areaIndex (2,3,8),true,(38343/125000)⟩,
   ⟨areaIndex (3,4,7),true,(123947/1000000)⟩, ⟨areaIndex (0,2,5),true,(226329/500000)⟩, ⟨areaIndex (1,2,3),true,(8431/50000)⟩,
   ⟨areaIndex (1,2,8),true,(5908/15625)⟩, ⟨areaIndex (2,4,7),true,(43617/200000)⟩, ⟨areaIndex (0,2,7),true,(38961/200000)⟩,
   ⟨areaIndex (1,2,7),true,(12007/62500)⟩, ⟨areaIndex (1,5,8),true,(62559/250000)⟩, ⟨areaIndex (1,3,9),true,(8801/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[110, 150, 155, 2, 5, 135],⟨areaIndex (1,3,8),false,(56677/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[133, 93, 157, 8, 184, 18, 181],⟨areaIndex (0,1,7),true,(22987/200000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 175, 165],⟨areaIndex (0,1,4),true,(60187/200000)⟩⟩, .regular ⟨.polynomial 24,[177, 176, 6],⟨areaIndex (0,3,4),true,(309947/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[176, 4, 105],⟨areaIndex (0,4,5),true,(22633/50000)⟩⟩, .regular ⟨.polynomial 27,[155, 6, 150],⟨areaIndex (3,5,9),true,(14907/40000)⟩⟩,
   .regular ⟨.polynomial 29,[189, 2, 3, 185, 149],⟨areaIndex (0,1,3),true,(35637/200000)⟩⟩, .regular ⟨.polynomial 30,[190, 162, 11, 13, 57],⟨areaIndex (1,2,5),true,(13531/50000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 2, 173, 166, 118],⟨areaIndex (1,3,9),true,(70519/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 110, 173, 164, 141],⟨areaIndex (1,5,8),true,(250261/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[164, 3, 171, 189, 16, 184, 114],⟨areaIndex (1,2,7),true,(192179/1000000)⟩⟩, .regular ⟨.polynomial 17,[0, 172, 165],⟨areaIndex (1,2,8),true,(378179/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(378179/1000000)⟩, ⟨areaIndex (1,2,7),true,(192179/1000000)⟩, ⟨areaIndex (1,5,8),true,(250261/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(70519/500000)⟩, ⟨areaIndex (1,2,5),true,(13531/50000)⟩, ⟨areaIndex (0,1,3),true,(35637/200000)⟩,
   ⟨areaIndex (3,5,9),true,(14907/40000)⟩, ⟨areaIndex (0,4,5),true,(22633/50000)⟩, ⟨areaIndex (0,3,4),true,(309947/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(60187/200000)⟩, ⟨areaIndex (0,1,7),true,(22987/200000)⟩, ⟨areaIndex (1,3,8),false,(56677/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.support 33 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [0, 11] ⟨areaIndex (1,2,3),true,(168657/1000000)⟩, .regular ⟨.polynomial 20,[8],⟨areaIndex (0,2,5),true,(22633/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[148, 115, 4, 176, 1, 174, 32],⟨areaIndex (2,3,8),true,(76687/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[149, 116, 5, 177, 6, 166, 9],⟨areaIndex (3,8,9),true,(186947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[126, 166, 171, 1, 3, 151],⟨areaIndex (1,3,8),false,(283383/500000)⟩⟩, .regular ⟨.polynomial 27,[167, 1, 162],⟨areaIndex (3,5,9),true,(372947/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[201, 173, 4, 6, 68],⟨areaIndex (1,2,5),true,(270663/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 1, 184, 177, 129],⟨areaIndex (1,3,9),true,(8819/62500)⟩⟩,
   .regular ⟨.polynomial 5,[1, 121, 184, 175, 152],⟨areaIndex (1,5,8),true,(125133/500000)⟩⟩, .regular ⟨.polynomial 7,[175, 14, 182, 200, 9, 195, 125],⟨areaIndex (1,2,7),true,(3003/15625)⟩⟩,
   .regular ⟨.polynomial 17,[0, 183, 176],⟨areaIndex (1,2,8),true,(23637/62500)⟩⟩, .support 33 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [0, 6] ⟨areaIndex (1,2,3),true,(21083/125000)⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(21083/125000)⟩, ⟨areaIndex (1,2,8),true,(23637/62500)⟩, ⟨areaIndex (1,2,7),true,(3003/15625)⟩,
   ⟨areaIndex (1,5,8),true,(125133/500000)⟩, ⟨areaIndex (1,3,9),true,(8819/62500)⟩, ⟨areaIndex (1,2,5),true,(270663/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(372947/1000000)⟩, ⟨areaIndex (1,3,8),false,(283383/500000)⟩, ⟨areaIndex (3,8,9),true,(186947/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(76687/250000)⟩, ⟨areaIndex (0,2,5),true,(22633/50000)⟩, ⟨areaIndex (1,2,3),true,(168657/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[158, 125, 3, 186, 0, 184, 42],⟨areaIndex (2,3,8),true,(306749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[159, 126, 4, 187, 5, 176, 7],⟨areaIndex (3,8,9),true,(187041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[136, 176, 181, 1, 2, 161],⟨areaIndex (1,3,8),false,(113353/200000)⟩⟩, .regular ⟨.polynomial 27,[177, 1, 172],⟨areaIndex (3,5,9),true,(373041/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[211, 183, 14, 5, 78],⟨areaIndex (1,2,5),true,(270671/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 1, 194, 187, 139],⟨areaIndex (1,3,9),true,(35281/250000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 131, 194, 185, 162],⟨areaIndex (1,5,8),true,(250267/1000000)⟩⟩, .regular ⟨.polynomial 7,[185, 24, 192, 210, 8, 205, 135],⟨areaIndex (1,2,7),true,(38439/200000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 193, 186],⟨areaIndex (1,2,8),true,(75639/200000)⟩⟩, .support 33 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [0, 6] ⟨areaIndex (1,2,3),true,(84333/500000)⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[168, 135, 3, 196, 4, 185, 6],⟨areaIndex (3,8,9),true,(187073/1000000)⟩⟩, .regular ⟨.polynomial 27,[185, 0, 180],⟨areaIndex (3,5,9),true,(373073/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(373073/1000000)⟩, ⟨areaIndex (3,8,9),true,(187073/1000000)⟩, ⟨areaIndex (1,2,3),true,(84333/500000)⟩,
   ⟨areaIndex (1,2,8),true,(75639/200000)⟩, ⟨areaIndex (1,2,7),true,(38439/200000)⟩, ⟨areaIndex (1,5,8),true,(250267/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(35281/250000)⟩, ⟨areaIndex (1,2,5),true,(270671/1000000)⟩, ⟨areaIndex (3,5,9),true,(373041/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(113353/200000)⟩, ⟨areaIndex (3,8,9),true,(187041/1000000)⟩, ⟨areaIndex (2,3,8),true,(306749/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 2,[2, 0, 201, 194, 146],⟨areaIndex (1,3,9),true,(141131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[171, 138, 6, 199, 0, 188, 1],⟨areaIndex (3,8,9),true,(187083/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[188, 0, 183],⟨areaIndex (3,5,9),true,(373083/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(373083/1000000)⟩, ⟨areaIndex (3,8,9),true,(187083/1000000)⟩, ⟨areaIndex (1,3,9),true,(141131/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(373083/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state14.contains) = true := by decide +kernel
  intro e he
  exact hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmppppmStage0
