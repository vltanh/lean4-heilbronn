module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121299/1000000),(692393/1000000)), ((52917/500000),(589857/1000000)), ((93/250),(87253/100000)), ((41603/100000),(907/1000)), ((52917/500000),(87253/100000)), ((214453/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((158757/500000),(907/1000)), ((121299/1000000),(396223/500000)), ((52917/500000),(695331/1000000)), ((7721/62500),(34201/40000)), ((156737/200000),(1)), ((177419/1000000),(119149/157000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,5),false,(87253/100000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩, ⟨areaIndex (1,4,5),false,(87253/100000)⟩, ⟨areaIndex (1,2,5),false,(95837/125000)⟩,
   ⟨areaIndex (1,2,4),false,(95837/125000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(878701/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(76669298353/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(76669298353/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(87253/100000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(12747/100000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(105327750317/250000000000)⟩, ⟨areaIndex (1,3,4),true,(153758589/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(12035595429/100000000000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(52917/500000)⟩, ⟨areaIndex (0,1,3),true,(76245780327/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (87253/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (76497038633/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (87253/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (95837/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (95837/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (76669298353/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (76669298353/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (87253/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (12747/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (105327750317/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (153758589/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (12035595429/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (52917/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (76245780327/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 7 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 8 1 2 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 8 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 2 4 5 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 4 1 3 5 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 4 5 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 5 1 3 4 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 2 4 5 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,4,5,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,2,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,5,7) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,2,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,5,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,3,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 0 4 2 5 7 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 5 0 3 4 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 5 0 3 4 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 5 1 3 8 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 4 8 0 1 2 5

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 4 8 2 3 5 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 7 8 2 3 5 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,5,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,2,4,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,3,5,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,4,5,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (1,5,7,8)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (2,5,7,8)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (0,2,3) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (0,4,5) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 2 5 0 3 4 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 2 5 0 4 8 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 5 9 0 1 3 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (2,4,5,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (0,5,9) 8

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 2 5 0 3 8 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (2,5,7,9)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (1,4,5) 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (1,5,9) 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 5 9 0 1 4 8

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨4,0,3,5,7⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (0,3,4,7)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (0,5,8,9)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (1,2,5,9)

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (1,3,4,7)

def clause85 : Clause := [(relation85.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 27, 17],⟨areaIndex (2,5,7),false,(68653/100000)⟩⟩, .regular ⟨.polynomial 0,[2, 28, 27],⟨areaIndex (4,5,7),false,(50053/100000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 27, 18],⟨areaIndex (2,4,8),false,(68653/100000)⟩⟩, .regular ⟨.polynomial 2,[57, 27, 51, 42, 13],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 3,[35, 30, 34, 31, 5],⟨areaIndex (2,3,7),true,(11473/100000)⟩⟩, .regular ⟨.polynomial 4,[36, 29, 34, 33, 7],⟨areaIndex (2,4,9),true,(158489/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[33, 30, 0, 32, 7],⟨areaIndex (2,7,9),true,(124649/1000000)⟩⟩, .regular ⟨.polynomial 6,[44, 2, 43, 37, 14],⟨areaIndex (3,5,7),true,(162649/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[36, 0, 34, 30, 10],⟨areaIndex (4,5,7),true,(719/5000)⟩⟩, .regular ⟨.polynomial 8,[37, 28, 33, 31, 11],⟨areaIndex (4,5,9),true,(133709/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[40, 25, 35, 2, 9],⟨areaIndex (3,5,8),true,(29011/250000)⟩⟩, .regular ⟨.polynomial 10,[39, 26, 36, 2, 10],⟨areaIndex (4,5,8),true,(113491/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(113491/1000000)⟩, ⟨areaIndex (3,5,8),true,(29011/250000)⟩, ⟨areaIndex (4,5,9),true,(133709/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(719/5000)⟩, ⟨areaIndex (3,5,7),true,(162649/1000000)⟩, ⟨areaIndex (2,7,9),true,(124649/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(158489/1000000)⟩, ⟨areaIndex (2,3,7),true,(11473/100000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩,
   ⟨areaIndex (2,4,8),false,(68653/100000)⟩, ⟨areaIndex (4,5,7),false,(50053/100000)⟩, ⟨areaIndex (2,5,7),false,(68653/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[37, 26, 36, 27, 11],⟨areaIndex (5,8,9),true,(10661/100000)⟩⟩, .regular ⟨.polynomial 12,[58, 39, 56, 40, 11],⟨areaIndex (0,2,7),true,(51839/500000)⟩⟩,
   .regular ⟨.polynomial 13,[49, 40, 47, 41, 12],⟨areaIndex (1,2,7),true,(51839/500000)⟩⟩, .regular ⟨.polynomial 14,[46, 58, 37, 1, 43, 61, 17],⟨areaIndex (0,4,7),true,(113681/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[56, 58, 44, 65, 12, 60, 20],⟨areaIndex (0,2,8),true,(114949/1000000)⟩⟩, .regular ⟨.polynomial 16,[48, 59, 39, 0, 47, 61, 18],⟨areaIndex (0,3,8),true,(99809/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[46, 54, 44, 56, 45, 55, 25],⟨areaIndex (4,5,7),true,(211271/1000000)⟩⟩, .regular ⟨.polynomial 18,[56, 46, 52, 50, 55, 47, 25],⟨areaIndex (3,5,7),true,(181673/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[35, 14, 33, 48, 7, 47, 17],⟨areaIndex (5,7,9),true,(129923/1000000)⟩⟩, .regular ⟨.polynomial 20,[59, 47, 42, 17, 57, 49, 23],⟨areaIndex (1,4,7),true,(2429/20000)⟩⟩,
   .regular ⟨.polynomial 21,[50, 35, 12, 45, 16, 37, 22],⟨areaIndex (4,7,8),true,(6297/62500)⟩⟩, .regular ⟨.polynomial 22,[9, 69, 18],⟨areaIndex (0,2,3),true,(19463/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(19463/62500)⟩, ⟨areaIndex (4,7,8),true,(6297/62500)⟩, ⟨areaIndex (1,4,7),true,(2429/20000)⟩,
   ⟨areaIndex (5,7,9),true,(129923/1000000)⟩, ⟨areaIndex (3,5,7),true,(181673/1000000)⟩, ⟨areaIndex (4,5,7),true,(211271/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(99809/1000000)⟩, ⟨areaIndex (0,2,8),true,(114949/1000000)⟩, ⟨areaIndex (0,4,7),true,(113681/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(51839/500000)⟩, ⟨areaIndex (0,2,7),true,(51839/500000)⟩, ⟨areaIndex (5,8,9),true,(10661/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[10, 8, 51],⟨areaIndex (0,2,4),true,(310359/1000000)⟩⟩, .regular ⟨.polynomial 24,[69, 67, 13],⟨areaIndex (0,4,5),true,(299491/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 62, 21],⟨areaIndex (1,2,3),true,(19463/62500)⟩⟩, .regular ⟨.polynomial 26,[22, 50, 45],⟨areaIndex (2,3,8),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 27,[29, 55, 9],⟨areaIndex (2,5,7),false,(568259/1000000)⟩⟩, .regular ⟨.polynomial 28,[56, 52, 6],⟨areaIndex (2,4,8),true,(8961/31250)⟩⟩,
   .regular ⟨.polynomial 29,[53, 23, 43],⟨areaIndex (2,8,9),true,(310649/1000000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (1,2,5),true,(19463/62500)⟩⟩,
   .regular ⟨.polynomial 31,[6],⟨areaIndex (0,2,5),true,(299491/1000000)⟩⟩, .regular ⟨.polynomial 32,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 33,[62],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,5, false⟩,[47, 62, 19, 21, 46, 44],⟨areaIndex (0,5,7),false,(342487/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(342487/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(299491/1000000)⟩, ⟨areaIndex (1,2,5),true,(19463/62500)⟩, ⟨areaIndex (2,8,9),true,(310649/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(8961/31250)⟩, ⟨areaIndex (2,5,7),false,(568259/1000000)⟩, ⟨areaIndex (2,3,8),true,(30073/100000)⟩,
   ⟨areaIndex (1,2,3),true,(19463/62500)⟩, ⟨areaIndex (0,4,5),true,(299491/1000000)⟩, ⟨areaIndex (0,2,4),true,(310359/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[45, 24, 78, 80, 89, 74, 73],⟨areaIndex (1,3,8),true,(185253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[46, 25, 79, 81, 87, 15, 70],⟨areaIndex (1,7,8),true,(29753/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[47, 26, 80, 82, 84, 59, 18],⟨areaIndex (3,7,8),true,(25939/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 54, 80, 81, 86, 61, 60],⟨areaIndex (3,4,8),true,(48357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[47, 35, 76, 25, 92, 15, 87],⟨areaIndex (0,4,7),true,(13541/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[48, 36, 77, 26, 90, 24, 23],⟨areaIndex (0,7,8),true,(48479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[49, 37, 78, 27, 76, 12, 2],⟨areaIndex (4,7,8),true,(59759/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,5, false⟩,[49, 70, 21, 28, 48, 47],⟨areaIndex (1,5,7),false,(93741/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[0, 59, 6, 76, 82, 66, 65],⟨areaIndex (3,4,8),true,(50267/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 25, 71, 40, 99, 98, 96],⟨areaIndex (0,1,7),true,(1113/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[12, 26, 72, 41, 22, 13],⟨areaIndex (0,2,7),true,(5347/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[13, 27, 73, 42, 20, 15],⟨areaIndex (1,2,7),true,(67591/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(67591/500000)⟩, ⟨areaIndex (0,2,7),true,(5347/40000)⟩, ⟨areaIndex (0,1,7),true,(1113/10000)⟩,
   ⟨areaIndex (3,4,8),true,(50267/500000)⟩, ⟨areaIndex (1,5,7),false,(93741/125000)⟩, ⟨areaIndex (4,7,8),true,(59759/500000)⟩,
   ⟨areaIndex (0,7,8),true,(48479/500000)⟩, ⟨areaIndex (0,4,7),true,(13541/100000)⟩, ⟨areaIndex (3,4,8),true,(48357/500000)⟩,
   ⟨areaIndex (3,7,8),true,(25939/250000)⟩, ⟨areaIndex (1,7,8),true,(29753/250000)⟩, ⟨areaIndex (1,3,8),true,(185253/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 37, 73, 20, 102, 101, 99],⟨areaIndex (0,1,8),true,(991/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[20, 64, 72, 74, 16, 92],⟨areaIndex (0,5,8),true,(47337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[21, 65, 73, 75, 18, 83],⟨areaIndex (1,5,8),true,(6039/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[22, 66, 74, 76, 81, 31],⟨areaIndex (3,5,8),true,(14331/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[23, 67, 75, 77, 80, 33],⟨areaIndex (4,5,8),true,(74077/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[24, 68, 76, 78, 77, 32],⟨areaIndex (5,8,9),true,(134841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[54, 0, 23, 79, 54],⟨areaIndex (2,8,9),false,(341237/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 68, 48, 78, 86, 10, 75],⟨areaIndex (3,4,7),true,(99073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 69, 49, 79, 86, 4, 75],⟨areaIndex (3,5,7),true,(92043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[2, 70, 50, 80, 85, 4, 47],⟨areaIndex (4,5,7),true,(212697/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 73],⟨areaIndex (2,3,5),true,(351803/500000)⟩⟩, .regular ⟨.polynomial 35,[16, 74],⟨areaIndex (2,4,5),true,(89921/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(89921/125000)⟩, ⟨areaIndex (2,3,5),true,(351803/500000)⟩, ⟨areaIndex (4,5,7),true,(212697/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(92043/500000)⟩, ⟨areaIndex (3,4,7),true,(99073/1000000)⟩, ⟨areaIndex (2,8,9),false,(341237/500000)⟩,
   ⟨areaIndex (5,8,9),true,(134841/1000000)⟩, ⟨areaIndex (4,5,8),true,(74077/500000)⟩, ⟨areaIndex (3,5,8),true,(14331/100000)⟩,
   ⟨areaIndex (1,5,8),true,(6039/62500)⟩, ⟨areaIndex (0,5,8),true,(47337/500000)⟩, ⟨areaIndex (0,1,8),true,(991/10000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[13, 19, 87],⟨areaIndex (0,2,4),true,(72417/200000)⟩⟩, .regular ⟨.polynomial 37,[11, 19, 76],⟨areaIndex (0,5,7),true,(35579/125000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 98, 57],⟨areaIndex (1,2,3),true,(5358/15625)⟩⟩, .regular ⟨.polynomial 39,[15, 41, 90],⟨areaIndex (1,2,4),true,(5463/15625)⟩⟩,
   .regular ⟨.polynomial 40,[27, 13, 12],⟨areaIndex (1,3,5),true,(425187/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 27, 80],⟨areaIndex (1,5,7),true,(77159/250000)⟩⟩,
   .regular ⟨.polynomial 42,[61, 89, 27],⟨areaIndex (2,3,8),true,(155743/500000)⟩⟩, .regular ⟨.polynomial 0,[68, 94, 9],⟨areaIndex (2,5,7),false,(566833/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[69, 93, 15],⟨areaIndex (2,4,8),false,(39461/62500)⟩⟩, .regular ⟨.polynomial 43,[96, 92, 26],⟨areaIndex (2,4,8),true,(152759/500000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 96, 37, 97, 71],⟨areaIndex (0,2,7),true,(147701/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 97, 39, 98, 72],⟨areaIndex (1,2,7),true,(14499/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(14499/100000)⟩, ⟨areaIndex (0,2,7),true,(147701/1000000)⟩, ⟨areaIndex (2,4,8),true,(152759/500000)⟩,
   ⟨areaIndex (2,4,8),false,(39461/62500)⟩, ⟨areaIndex (2,5,7),false,(566833/1000000)⟩, ⟨areaIndex (2,3,8),true,(155743/500000)⟩,
   ⟨areaIndex (1,5,7),true,(77159/250000)⟩, ⟨areaIndex (1,3,5),true,(425187/1000000)⟩, ⟨areaIndex (1,2,4),true,(5463/15625)⟩,
   ⟨areaIndex (1,2,3),true,(5358/15625)⟩, ⟨areaIndex (0,5,7),true,(35579/125000)⟩, ⟨areaIndex (0,2,4),true,(72417/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 3,[103, 98, 13, 99, 73],⟨areaIndex (2,3,7),true,(57877/500000)⟩⟩, .regular ⟨.polynomial 4,[104, 97, 102, 13, 39],⟨areaIndex (2,4,9),true,(34259/200000)⟩⟩,
   .regular ⟨.polynomial 5,[101, 98, 0, 100, 75],⟨areaIndex (2,7,9),true,(16093/125000)⟩⟩, .regular ⟨.polynomial 46,[12, 95, 113, 104, 40],⟨areaIndex (1,3,9),true,(37737/250000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 96, 105, 98, 41],⟨areaIndex (3,5,9),true,(48421/200000)⟩⟩, .regular ⟨.polynomial 48,[10, 97, 106, 32, 42],⟨areaIndex (3,8,9),true,(125221/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 98, 4, 100, 43],⟨areaIndex (4,5,9),true,(270691/1000000)⟩⟩, .regular ⟨.polynomial 50,[46, 94, 17, 104, 11],⟨areaIndex (0,5,8),true,(23959/250000)⟩⟩,
   .regular ⟨.polynomial 51,[48, 95, 14, 105, 12],⟨areaIndex (1,5,8),true,(10173/100000)⟩⟩, .regular ⟨.polynomial 9,[22, 96, 106, 24, 13],⟨areaIndex (3,5,8),true,(145643/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[22, 97, 107, 24, 14],⟨areaIndex (4,5,8),true,(152923/1000000)⟩⟩, .regular ⟨.polynomial 11,[108, 62, 107, 98, 15],⟨areaIndex (5,8,9),true,(6759/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(6759/50000)⟩, ⟨areaIndex (4,5,8),true,(152923/1000000)⟩, ⟨areaIndex (3,5,8),true,(145643/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(10173/100000)⟩, ⟨areaIndex (0,5,8),true,(23959/250000)⟩, ⟨areaIndex (4,5,9),true,(270691/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(125221/1000000)⟩, ⟨areaIndex (3,5,9),true,(48421/200000)⟩, ⟨areaIndex (1,3,9),true,(37737/250000)⟩,
   ⟨areaIndex (2,7,9),true,(16093/125000)⟩, ⟨areaIndex (2,4,9),true,(34259/200000)⟩, ⟨areaIndex (2,3,7),true,(57877/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[110, 128, 99, 23, 109, 43, 93],⟨areaIndex (2,7,8),true,(23547/250000)⟩⟩, .regular ⟨.polynomial 15,[21, 5, 25, 36, 53, 129, 89],⟨areaIndex (0,2,8),true,(76649/500000)⟩⟩,
   .regular ⟨.polynomial 18,[21, 113, 20, 117, 122, 26, 92],⟨areaIndex (3,5,7),true,(190147/1000000)⟩⟩, .regular ⟨.polynomial 19,[102, 13, 100, 27, 3, 114, 18],⟨areaIndex (5,7,9),true,(151103/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[135, 114, 32, 55, 134, 28, 54],⟨areaIndex (0,4,7),true,(143497/1000000)⟩⟩, .regular ⟨.polynomial 54,[136, 114, 44, 56, 133, 30, 90],⟨areaIndex (0,3,8),true,(122331/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[128, 116, 34, 58, 126, 30, 56],⟨areaIndex (1,4,7),true,(155073/1000000)⟩⟩, .regular ⟨.polynomial 55,[54, 115, 13, 59, 15, 116, 57],⟨areaIndex (1,8,9),true,(100109/500000)⟩⟩,
   .regular ⟨.polynomial 56,[146, 9, 60, 136, 143, 22, 103],⟨areaIndex (1,4,8),true,(46691/500000)⟩⟩, .regular ⟨.polynomial 57,[16, 23, 117, 48, 122, 10, 59],⟨areaIndex (4,8,9),true,(43539/250000)⟩⟩,
   .regular ⟨.polynomial 58,[35, 107, 17, 9, 123, 109, 94],⟨areaIndex (3,7,8),true,(106433/1000000)⟩⟩, .regular ⟨.polynomial 23,[24, 6, 122],⟨areaIndex (0,2,4),true,(192099/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(192099/500000)⟩, ⟨areaIndex (3,7,8),true,(106433/1000000)⟩, ⟨areaIndex (4,8,9),true,(43539/250000)⟩,
   ⟨areaIndex (1,4,8),true,(46691/500000)⟩, ⟨areaIndex (1,8,9),true,(100109/500000)⟩, ⟨areaIndex (1,4,7),true,(155073/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(122331/1000000)⟩, ⟨areaIndex (0,4,7),true,(143497/1000000)⟩, ⟨areaIndex (5,7,9),true,(151103/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(190147/1000000)⟩, ⟨areaIndex (0,2,8),true,(76649/500000)⟩, ⟨areaIndex (2,7,8),true,(23547/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[140, 16, 13],⟨areaIndex (0,4,5),true,(341759/1000000)⟩⟩, .regular ⟨.polynomial 59,[17, 55, 112],⟨areaIndex (0,5,7),true,(142897/500000)⟩⟩,
   .regular ⟨.polynomial 25,[26, 134, 25],⟨areaIndex (1,2,3),true,(22109/62500)⟩⟩, .regular ⟨.polynomial 60,[27, 8, 126],⟨areaIndex (1,2,4),true,(393063/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[63, 19, 18],⟨areaIndex (1,3,5),true,(216313/500000)⟩⟩, .regular ⟨.polynomial 62,[8, 20, 18],⟨areaIndex (1,4,5),true,(69607/200000)⟩⟩,
   .regular ⟨.polynomial 63,[21, 64, 117],⟨areaIndex (1,5,7),true,(156871/500000)⟩⟩, .regular ⟨.polynomial 28,[130, 18, 60],⟨areaIndex (2,4,8),true,(153353/500000)⟩⟩,
   .regular ⟨.polynomial 64,[129, 19, 119],⟨areaIndex (2,5,7),true,(70047/250000)⟩⟩, .regular ⟨.polynomial 29,[20, 30, 118],⟨areaIndex (2,8,9),true,(78983/250000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(22109/62500)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (0,2,5),true,(341759/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(341759/1000000)⟩, ⟨areaIndex (1,2,5),true,(22109/62500)⟩, ⟨areaIndex (2,8,9),true,(78983/250000)⟩,
   ⟨areaIndex (2,5,7),true,(70047/250000)⟩, ⟨areaIndex (2,4,8),true,(153353/500000)⟩, ⟨areaIndex (1,5,7),true,(156871/500000)⟩,
   ⟨areaIndex (1,4,5),true,(69607/200000)⟩, ⟨areaIndex (1,3,5),true,(216313/500000)⟩, ⟨areaIndex (1,2,4),true,(393063/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(22109/62500)⟩, ⟨areaIndex (0,5,7),true,(142897/500000)⟩, ⟨areaIndex (0,4,5),true,(341759/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[48],⟨areaIndex (2,3,4),false,(35079/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[118, 26, 29, 153, 162, 147, 8],⟨areaIndex (1,3,8),true,(18663/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[119, 27, 30, 154, 64, 19, 7],⟨areaIndex (1,7,8),true,(141327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[118, 38, 147, 39, 163, 15, 158],⟨areaIndex (0,4,7),true,(14617/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[119, 39, 148, 40, 63, 26, 22],⟨areaIndex (0,7,8),true,(6951/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[120, 40, 149, 41, 11, 53, 135],⟨areaIndex (4,5,7),true,(109737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[121, 41, 150, 42, 21, 10, 69],⟨areaIndex (4,7,8),true,(61731/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[121, 142, 24, 43, 8, 116],⟨areaIndex (2,5,7),false,(109461/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[119, 32, 24, 35, 154, 138, 136],⟨areaIndex (3,4,8),true,(25357/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[83, 30, 12, 44, 171, 170, 168],⟨areaIndex (0,1,7),true,(111377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[119, 4, 13, 145, 22, 10],⟨areaIndex (0,2,7),true,(159801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[120, 5, 14, 146, 19, 12],⟨areaIndex (1,2,7),true,(6557/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(6557/40000)⟩, ⟨areaIndex (0,2,7),true,(159801/1000000)⟩, ⟨areaIndex (0,1,7),true,(111377/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(25357/250000)⟩, ⟨areaIndex (2,5,7),false,(109461/200000)⟩, ⟨areaIndex (4,7,8),true,(61731/500000)⟩,
   ⟨areaIndex (4,5,7),true,(109737/500000)⟩, ⟨areaIndex (0,7,8),true,(6951/62500)⟩, ⟨areaIndex (0,4,7),true,(14617/100000)⟩,
   ⟨areaIndex (1,7,8),true,(141327/1000000)⟩, ⟨areaIndex (1,3,8),true,(18663/100000)⟩, ⟨areaIndex (2,3,4),false,(35079/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[121, 6, 15, 147, 151, 61],⟨areaIndex (2,3,7),true,(14491/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[122, 7, 16, 148, 47, 145],⟨areaIndex (2,7,9),true,(128977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[123, 39, 147, 18, 151, 142, 45],⟨areaIndex (3,8,9),true,(36353/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[7, 138, 38, 148, 15, 25],⟨areaIndex (0,5,8),true,(26659/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[8, 139, 39, 149, 17, 21],⟨areaIndex (1,5,8),true,(113421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 140, 40, 150, 66, 38],⟨areaIndex (3,5,8),true,(151869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[10, 141, 41, 151, 66, 12],⟨areaIndex (4,5,8),true,(159531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 142, 42, 152, 151, 39],⟨areaIndex (5,8,9),true,(71801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[128, 0, 22, 153, 128],⟨areaIndex (2,8,9),false,(673713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 142, 7, 44, 160, 12, 149],⟨areaIndex (3,4,7),true,(99371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 143, 8, 45, 71, 4, 53],⟨areaIndex (3,5,7),true,(120323/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[2, 144, 9, 46, 71, 4, 52],⟨areaIndex (4,5,7),true,(3943/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(3943/15625)⟩, ⟨areaIndex (3,5,7),true,(120323/500000)⟩, ⟨areaIndex (3,4,7),true,(99371/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(673713/1000000)⟩, ⟨areaIndex (5,8,9),true,(71801/500000)⟩, ⟨areaIndex (4,5,8),true,(159531/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(151869/1000000)⟩, ⟨areaIndex (1,5,8),true,(113421/1000000)⟩, ⟨areaIndex (0,5,8),true,(26659/250000)⟩,
   ⟨areaIndex (3,8,9),true,(36353/250000)⟩, ⟨areaIndex (2,7,9),true,(128977/1000000)⟩, ⟨areaIndex (2,3,7),true,(14491/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 34,[37, 147],⟨areaIndex (2,3,5),true,(706283/1000000)⟩⟩, .regular ⟨.polynomial 35,[18, 148],⟨areaIndex (2,4,5),true,(45207/62500)⟩⟩,
   .regular ⟨.polynomial 65,[15, 180, 13],⟨areaIndex (0,2,3),true,(368729/1000000)⟩⟩, .regular ⟨.polynomial 36,[16, 23, 162],⟨areaIndex (0,2,4),true,(398971/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[180, 12, 9],⟨areaIndex (0,4,5),true,(359167/1000000)⟩⟩, .regular ⟨.polynomial 37,[13, 24, 152],⟨areaIndex (0,5,7),true,(77713/250000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 174, 17],⟨areaIndex (1,2,3),true,(372853/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 48, 166],⟨areaIndex (1,2,4),true,(205999/500000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 29, 155],⟨areaIndex (1,5,7),true,(86937/250000)⟩⟩, .regular ⟨.polynomial 0,[142, 168, 9],⟨areaIndex (2,5,7),false,(263589/500000)⟩⟩,
   .regular ⟨.polynomial 1,[143, 167, 15],⟨areaIndex (2,4,8),false,(619999/1000000)⟩⟩, .regular ⟨.polynomial 43,[170, 58, 28],⟨areaIndex (2,4,8),true,(6213/20000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(6213/20000)⟩, ⟨areaIndex (2,4,8),false,(619999/1000000)⟩, ⟨areaIndex (2,5,7),false,(263589/500000)⟩,
   ⟨areaIndex (1,5,7),true,(86937/250000)⟩, ⟨areaIndex (1,2,4),true,(205999/500000)⟩, ⟨areaIndex (1,2,3),true,(372853/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(77713/250000)⟩, ⟨areaIndex (0,4,5),true,(359167/1000000)⟩, ⟨areaIndex (0,2,4),true,(398971/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(368729/1000000)⟩, ⟨areaIndex (2,4,5),true,(45207/62500)⟩, ⟨areaIndex (2,3,5),true,(706283/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 44,[8, 39, 36, 171, 145],⟨areaIndex (0,2,7),true,(32909/200000)⟩⟩, .regular ⟨.polynomial 45,[5, 40, 38, 172, 146],⟨areaIndex (1,2,7),true,(34001/200000)⟩⟩,
   .regular ⟨.polynomial 3,[177, 41, 13, 173, 147],⟨areaIndex (2,3,7),true,(116213/1000000)⟩⟩, .regular ⟨.polynomial 4,[178, 171, 176, 13, 113],⟨areaIndex (2,4,9),true,(1717/10000)⟩⟩,
   .regular ⟨.polynomial 5,[175, 172, 0, 43, 149],⟨areaIndex (2,7,9),true,(129107/1000000)⟩⟩, .regular ⟨.polynomial 67,[14, 169, 196, 178, 40],⟨areaIndex (0,3,9),true,(1013/6250)⟩⟩,
   .regular ⟨.polynomial 46,[11, 170, 188, 179, 41],⟨areaIndex (1,3,9),true,(43629/250000)⟩⟩, .regular ⟨.polynomial 47,[18, 171, 180, 173, 42],⟨areaIndex (3,5,9),true,(132439/500000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 172, 4, 174, 43],⟨areaIndex (4,5,9),true,(148301/500000)⟩⟩, .regular ⟨.polynomial 68,[45, 0, 16, 177, 154],⟨areaIndex (0,5,9),true,(100463/250000)⟩⟩,
   .regular ⟨.polynomial 50,[46, 169, 16, 179, 12],⟨areaIndex (0,5,8),true,(115127/1000000)⟩⟩, .regular ⟨.polynomial 51,[48, 170, 14, 180, 13],⟨areaIndex (1,5,8),true,(99/800)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(99/800)⟩, ⟨areaIndex (0,5,8),true,(115127/1000000)⟩, ⟨areaIndex (0,5,9),true,(100463/250000)⟩,
   ⟨areaIndex (4,5,9),true,(148301/500000)⟩, ⟨areaIndex (3,5,9),true,(132439/500000)⟩, ⟨areaIndex (1,3,9),true,(43629/250000)⟩,
   ⟨areaIndex (0,3,9),true,(1013/6250)⟩, ⟨areaIndex (2,7,9),true,(129107/1000000)⟩, ⟨areaIndex (2,4,9),true,(1717/10000)⟩,
   ⟨areaIndex (2,3,7),true,(116213/1000000)⟩, ⟨areaIndex (1,2,7),true,(34001/200000)⟩, ⟨areaIndex (0,2,7),true,(32909/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 9,[23, 171, 181, 25, 14],⟨areaIndex (3,5,8),true,(20881/125000)⟩⟩, .regular ⟨.polynomial 10,[23, 172, 182, 25, 15],⟨areaIndex (4,5,8),true,(172117/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[183, 70, 182, 173, 16],⟨areaIndex (5,8,9),true,(29817/200000)⟩⟩, .regular ⟨.polynomial 52,[54, 203, 174, 23, 184, 47, 168],⟨areaIndex (2,7,8),true,(6257/62500)⟩⟩,
   .regular ⟨.polynomial 15,[20, 5, 26, 111, 53, 204, 164],⟨areaIndex (0,2,8),true,(87109/500000)⟩⟩, .regular ⟨.polynomial 19,[176, 13, 174, 27, 2, 188, 18],⟨areaIndex (5,7,9),true,(78307/500000)⟩⟩,
   .regular ⟨.polynomial 53,[209, 57, 32, 54, 208, 28, 128],⟨areaIndex (0,4,7),true,(37197/250000)⟩⟩, .regular ⟨.polynomial 54,[210, 188, 46, 55, 207, 30, 164],⟨areaIndex (0,3,8),true,(31959/250000)⟩⟩,
   .regular ⟨.polynomial 69,[211, 188, 184, 56, 14, 30, 130],⟨areaIndex (0,4,9),true,(256389/1000000)⟩⟩, .regular ⟨.polynomial 70,[209, 189, 71, 57, 0, 190, 166],⟨areaIndex (0,8,9),true,(169513/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[204, 61, 36, 59, 202, 32, 132],⟨areaIndex (1,4,7),true,(8021/50000)⟩⟩, .regular ⟨.polynomial 55,[57, 191, 44, 60, 16, 192, 133],⟨areaIndex (1,8,9),true,(3397/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(3397/15625)⟩, ⟨areaIndex (1,4,7),true,(8021/50000)⟩, ⟨areaIndex (0,8,9),true,(169513/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(256389/1000000)⟩, ⟨areaIndex (0,3,8),true,(31959/250000)⟩, ⟨areaIndex (0,4,7),true,(37197/250000)⟩,
   ⟨areaIndex (5,7,9),true,(78307/500000)⟩, ⟨areaIndex (0,2,8),true,(87109/500000)⟩, ⟨areaIndex (2,7,8),true,(6257/62500)⟩,
   ⟨areaIndex (5,8,9),true,(29817/200000)⟩, ⟨areaIndex (4,5,8),true,(172117/1000000)⟩, ⟨areaIndex (3,5,8),true,(20881/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 56,[222, 10, 61, 212, 219, 24, 179],⟨areaIndex (1,4,8),true,(25367/250000)⟩⟩, .regular ⟨.polynomial 71,[222, 7, 205, 15, 51, 17, 172],⟨areaIndex (0,3,7),true,(23283/250000)⟩⟩,
   .regular ⟨.polynomial 21,[36, 183, 17, 10, 22, 185, 170],⟨areaIndex (4,7,8),true,(24811/200000)⟩⟩, .regular ⟨.polynomial 23,[26, 8, 198],⟨areaIndex (0,2,4),true,(406333/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[216, 17, 14],⟨areaIndex (0,4,5),true,(95061/250000)⟩⟩, .regular ⟨.polynomial 59,[18, 60, 188],⟨areaIndex (0,5,7),true,(319343/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[28, 210, 27],⟨areaIndex (1,2,3),true,(189609/500000)⟩⟩, .regular ⟨.polynomial 60,[29, 8, 202],⟨areaIndex (1,2,4),true,(16937/40000)⟩⟩,
   .regular ⟨.polynomial 61,[66, 20, 19],⟨areaIndex (1,3,5),true,(119357/250000)⟩⟩, .regular ⟨.polynomial 63,[21, 66, 192],⟨areaIndex (1,5,7),true,(358077/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[179, 203, 20],⟨areaIndex (2,4,8),false,(607413/1000000)⟩⟩, .regular ⟨.polynomial 28,[206, 19, 8],⟨areaIndex (2,4,8),true,(317167/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(317167/1000000)⟩, ⟨areaIndex (2,4,8),false,(607413/1000000)⟩, ⟨areaIndex (1,5,7),true,(358077/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(119357/250000)⟩, ⟨areaIndex (1,2,4),true,(16937/40000)⟩, ⟨areaIndex (1,2,3),true,(189609/500000)⟩,
   ⟨areaIndex (0,5,7),true,(319343/1000000)⟩, ⟨areaIndex (0,4,5),true,(95061/250000)⟩, ⟨areaIndex (0,2,4),true,(406333/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(24811/200000)⟩, ⟨areaIndex (0,3,7),true,(23283/250000)⟩, ⟨areaIndex (1,4,8),true,(25367/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 64,[205, 20, 195],⟨areaIndex (2,5,7),true,(8941/31250)⟩⟩, .regular ⟨.polynomial 29,[21, 32, 194],⟨areaIndex (2,8,9),true,(322219/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(189609/500000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (0,2,5),true,(95061/250000)⟩⟩,
   .regular ⟨.polynomial 33,[50],⟨areaIndex (2,3,4),false,(17293/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[194, 27, 30, 229, 238, 223, 8],⟨areaIndex (1,3,8),true,(6003/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[195, 28, 31, 230, 68, 19, 8],⟨areaIndex (1,7,8),true,(74333/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[196, 29, 32, 231, 17, 57, 56],⟨areaIndex (3,7,8),true,(55981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[195, 41, 224, 42, 240, 16, 235],⟨areaIndex (0,4,7),true,(149659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[196, 42, 225, 43, 140, 28, 25],⟨areaIndex (0,7,8),true,(23241/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[197, 43, 226, 44, 21, 10, 73],⟨areaIndex (4,7,8),true,(16293/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[194, 32, 23, 35, 229, 213, 211],⟨areaIndex (3,4,8),true,(20459/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(20459/200000)⟩, ⟨areaIndex (4,7,8),true,(16293/125000)⟩, ⟨areaIndex (0,7,8),true,(23241/200000)⟩,
   ⟨areaIndex (0,4,7),true,(149659/1000000)⟩, ⟨areaIndex (3,7,8),true,(55981/500000)⟩, ⟨areaIndex (1,7,8),true,(74333/500000)⟩,
   ⟨areaIndex (1,3,8),true,(6003/31250)⟩, ⟨areaIndex (2,3,4),false,(17293/62500)⟩, ⟨areaIndex (0,2,5),true,(95061/250000)⟩,
   ⟨areaIndex (1,2,5),true,(189609/500000)⟩, ⟨areaIndex (2,8,9),true,(322219/1000000)⟩, ⟨areaIndex (2,5,7),true,(8941/31250)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[158, 61, 11, 45, 246, 245, 243],⟨areaIndex (0,1,7),true,(55883/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[194, 61, 12, 220, 21, 9],⟨areaIndex (0,2,7),true,(173769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[195, 62, 13, 221, 18, 11],⟨areaIndex (1,2,7),true,(35853/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[196, 63, 14, 222, 226, 62],⟨areaIndex (2,3,7),true,(117079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[197, 64, 15, 223, 48, 220],⟨areaIndex (2,7,9),true,(130273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[198, 39, 222, 17, 226, 217, 45],⟨areaIndex (3,8,9),true,(77739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[56, 213, 38, 223, 14, 24],⟨areaIndex (0,5,8),true,(61707/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[57, 214, 39, 224, 16, 21],⟨areaIndex (1,5,8),true,(65033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[58, 215, 40, 225, 224, 38],⟨areaIndex (5,8,9),true,(150057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[201, 0, 19, 226, 201],⟨areaIndex (2,8,9),false,(333629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 215, 5, 42, 233, 10, 222],⟨areaIndex (3,4,7),true,(99619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 216, 6, 43, 70, 46, 51],⟨areaIndex (3,5,7),true,(128441/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(128441/500000)⟩, ⟨areaIndex (3,4,7),true,(99619/1000000)⟩, ⟨areaIndex (2,8,9),false,(333629/500000)⟩,
   ⟨areaIndex (5,8,9),true,(150057/1000000)⟩, ⟨areaIndex (1,5,8),true,(65033/500000)⟩, ⟨areaIndex (0,5,8),true,(61707/500000)⟩,
   ⟨areaIndex (3,8,9),true,(77739/500000)⟩, ⟨areaIndex (2,7,9),true,(130273/1000000)⟩, ⟨areaIndex (2,3,7),true,(117079/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(35853/200000)⟩, ⟨areaIndex (0,2,7),true,(173769/1000000)⟩, ⟨areaIndex (0,1,7),true,(55883/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[2, 217, 7, 44, 70, 46, 51],⟨areaIndex (4,5,7),true,(267617/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 220],⟨areaIndex (2,3,5),true,(177953/250000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 221],⟨areaIndex (2,4,5),true,(365097/500000)⟩⟩, .regular ⟨.polynomial 65,[13, 37, 11],⟨areaIndex (0,2,3),true,(19199/50000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 19, 235],⟨areaIndex (0,2,4),true,(104107/250000)⟩⟩, .regular ⟨.polynomial 37,[10, 19, 224],⟨areaIndex (0,5,7),true,(332619/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[11, 44, 9],⟨areaIndex (0,5,9),true,(55373/125000)⟩⟩, .regular ⟨.polynomial 38,[16, 247, 15],⟨areaIndex (1,2,3),true,(12167/31250)⟩⟩,
   .regular ⟨.polynomial 39,[17, 45, 239],⟨areaIndex (1,2,4),true,(86537/200000)⟩⟩, .regular ⟨.polynomial 41,[13, 26, 228],⟨areaIndex (1,5,7),true,(92933/250000)⟩⟩,
   .regular ⟨.polynomial 0,[215, 241, 9],⟨areaIndex (2,5,7),false,(511913/1000000)⟩⟩, .regular ⟨.polynomial 43,[242, 55, 24],⟨areaIndex (2,4,8),true,(5054/15625)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(5054/15625)⟩, ⟨areaIndex (2,5,7),false,(511913/1000000)⟩, ⟨areaIndex (1,5,7),true,(92933/250000)⟩,
   ⟨areaIndex (1,2,4),true,(86537/200000)⟩, ⟨areaIndex (1,2,3),true,(12167/31250)⟩, ⟨areaIndex (0,5,9),true,(55373/125000)⟩,
   ⟨areaIndex (0,5,7),true,(332619/1000000)⟩, ⟨areaIndex (0,2,4),true,(104107/250000)⟩, ⟨areaIndex (0,2,3),true,(19199/50000)⟩,
   ⟨areaIndex (2,4,5),true,(365097/500000)⟩, ⟨areaIndex (2,3,5),true,(177953/250000)⟩, ⟨areaIndex (4,5,7),true,(267617/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 44,[7, 35, 32, 243, 217],⟨areaIndex (0,2,7),true,(4427/25000)⟩⟩, .regular ⟨.polynomial 45,[4, 36, 34, 244, 218],⟨areaIndex (1,2,7),true,(182301/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[249, 37, 12, 245, 219],⟨areaIndex (2,3,7),true,(29417/250000)⟩⟩, .regular ⟨.polynomial 4,[250, 243, 248, 12, 185],⟨areaIndex (2,4,9),true,(34481/200000)⟩⟩,
   .regular ⟨.polynomial 5,[247, 244, 0, 39, 221],⟨areaIndex (2,7,9),true,(16313/125000)⟩⟩, .regular ⟨.polynomial 67,[13, 241, 268, 250, 36],⟨areaIndex (0,3,9),true,(42379/250000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 242, 260, 251, 37],⟨areaIndex (1,3,9),true,(91273/500000)⟩⟩, .regular ⟨.polynomial 47,[17, 243, 252, 245, 38],⟨areaIndex (3,5,9),true,(16907/62500)⟩⟩,
   .regular ⟨.polynomial 49,[17, 244, 4, 246, 39],⟨areaIndex (4,5,9),true,(15169/50000)⟩⟩, .regular ⟨.polynomial 50,[41, 240, 15, 250, 10],⟨areaIndex (0,5,8),true,(64753/500000)⟩⟩,
   .regular ⟨.polynomial 51,[43, 241, 12, 251, 11],⟨areaIndex (1,5,8),true,(68213/500000)⟩⟩, .regular ⟨.polynomial 9,[21, 242, 252, 23, 12],⟨areaIndex (3,5,8),true,(10999/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(10999/62500)⟩, ⟨areaIndex (1,5,8),true,(68213/500000)⟩, ⟨areaIndex (0,5,8),true,(64753/500000)⟩,
   ⟨areaIndex (4,5,9),true,(15169/50000)⟩, ⟨areaIndex (3,5,9),true,(16907/62500)⟩, ⟨areaIndex (1,3,9),true,(91273/500000)⟩,
   ⟨areaIndex (0,3,9),true,(42379/250000)⟩, ⟨areaIndex (2,7,9),true,(16313/125000)⟩, ⟨areaIndex (2,4,9),true,(34481/200000)⟩,
   ⟨areaIndex (2,3,7),true,(29417/250000)⟩, ⟨areaIndex (1,2,7),true,(182301/1000000)⟩, ⟨areaIndex (0,2,7),true,(4427/25000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 10,[21, 243, 253, 23, 13],⟨areaIndex (4,5,8),true,(181273/1000000)⟩⟩, .regular ⟨.polynomial 11,[254, 67, 253, 244, 14],⟨areaIndex (5,8,9),true,(38633/250000)⟩⟩,
   .regular ⟨.polynomial 52,[49, 274, 245, 21, 255, 41, 239],⟨areaIndex (2,7,8),true,(103371/1000000)⟩⟩, .regular ⟨.polynomial 15,[18, 5, 24, 182, 48, 275, 235],⟨areaIndex (0,2,8),true,(93787/500000)⟩⟩,
   .regular ⟨.polynomial 19,[247, 12, 245, 25, 2, 259, 53],⟨areaIndex (5,7,9),true,(32371/200000)⟩⟩, .regular ⟨.polynomial 53,[280, 52, 30, 49, 63, 26, 199],⟨areaIndex (0,4,7),true,(77353/500000)⟩⟩,
   .regular ⟨.polynomial 54,[281, 259, 42, 50, 278, 28, 235],⟨areaIndex (0,3,8),true,(133277/1000000)⟩⟩, .regular ⟨.polynomial 74,[0, 259, 37, 51, 13, 260, 201],⟨areaIndex (0,8,9),true,(184541/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[274, 55, 33, 53, 272, 29, 202],⟨areaIndex (1,4,7),true,(5157/31250)⟩⟩, .regular ⟨.polynomial 55,[51, 261, 39, 54, 14, 262, 203],⟨areaIndex (1,8,9),true,(230707/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[292, 9, 55, 282, 289, 22, 249],⟨areaIndex (1,4,8),true,(53611/500000)⟩⟩, .regular ⟨.polynomial 71,[292, 6, 275, 28, 46, 15, 242],⟨areaIndex (0,3,7),true,(98629/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(98629/1000000)⟩, ⟨areaIndex (1,4,8),true,(53611/500000)⟩, ⟨areaIndex (1,8,9),true,(230707/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(5157/31250)⟩, ⟨areaIndex (0,8,9),true,(184541/1000000)⟩, ⟨areaIndex (0,3,8),true,(133277/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(77353/500000)⟩, ⟨areaIndex (5,7,9),true,(32371/200000)⟩, ⟨areaIndex (0,2,8),true,(93787/500000)⟩,
   ⟨areaIndex (2,7,8),true,(103371/1000000)⟩, ⟨areaIndex (5,8,9),true,(38633/250000)⟩, ⟨areaIndex (4,5,8),true,(181273/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 23,[23, 6, 267],⟨areaIndex (0,2,4),true,(212393/500000)⟩⟩, .regular ⟨.polynomial 24,[285, 15, 12],⟨areaIndex (0,4,5),true,(403779/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[16, 52, 257],⟨areaIndex (0,5,7),true,(338711/1000000)⟩⟩, .regular ⟨.polynomial 25,[25, 279, 24],⟨areaIndex (1,2,3),true,(392969/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[26, 7, 271],⟨areaIndex (1,2,4),true,(17613/40000)⟩⟩, .regular ⟨.polynomial 61,[59, 18, 17],⟨areaIndex (1,3,5),true,(252253/500000)⟩⟩,
   .regular ⟨.polynomial 63,[19, 59, 261],⟨areaIndex (1,5,7),true,(94523/250000)⟩⟩, .regular ⟨.polynomial 72,[248, 272, 18],⟨areaIndex (2,4,8),false,(598257/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[275, 17, 57],⟨areaIndex (2,4,8),true,(65343/200000)⟩⟩, .regular ⟨.polynomial 64,[274, 18, 264],⟨areaIndex (2,5,7),true,(289371/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 29, 263],⟨areaIndex (2,8,9),true,(523/1600)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(392969/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(392969/1000000)⟩, ⟨areaIndex (2,8,9),true,(523/1600)⟩, ⟨areaIndex (2,5,7),true,(289371/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(65343/200000)⟩, ⟨areaIndex (2,4,8),false,(598257/1000000)⟩, ⟨areaIndex (1,5,7),true,(94523/250000)⟩,
   ⟨areaIndex (1,3,5),true,(252253/500000)⟩, ⟨areaIndex (1,2,4),true,(17613/40000)⟩, ⟨areaIndex (1,2,3),true,(392969/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(338711/1000000)⟩, ⟨areaIndex (0,4,5),true,(403779/1000000)⟩, ⟨areaIndex (0,2,4),true,(212393/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 31,[10],⟨areaIndex (0,2,5),true,(403779/1000000)⟩⟩, .regular ⟨.polynomial 33,[46],⟨areaIndex (2,3,4),false,(134903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[263, 25, 28, 298, 307, 292, 8],⟨areaIndex (1,3,8),true,(48851/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[264, 26, 29, 299, 62, 18, 8],⟨areaIndex (1,7,8),true,(153067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[265, 27, 30, 300, 16, 53, 52],⟨areaIndex (3,7,8),true,(14749/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[264, 38, 293, 39, 208, 25, 22],⟨areaIndex (0,7,8),true,(119933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[265, 39, 294, 40, 19, 9, 66],⟨areaIndex (4,7,8),true,(133203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[262, 29, 21, 32, 297, 281, 279],⟨areaIndex (3,4,8),true,(51317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[226, 56, 10, 41, 314, 313, 311],⟨areaIndex (0,1,7),true,(5599/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[262, 56, 11, 288, 20, 8],⟨areaIndex (0,2,7),true,(36783/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[263, 57, 12, 289, 17, 10],⟨areaIndex (1,2,7),true,(187917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[264, 58, 13, 290, 294, 57],⟨areaIndex (2,3,7),true,(1846/15625)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(1846/15625)⟩, ⟨areaIndex (1,2,7),true,(187917/1000000)⟩, ⟨areaIndex (0,2,7),true,(36783/200000)⟩,
   ⟨areaIndex (0,1,7),true,(5599/50000)⟩, ⟨areaIndex (3,4,8),true,(51317/500000)⟩, ⟨areaIndex (4,7,8),true,(133203/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(119933/1000000)⟩, ⟨areaIndex (3,7,8),true,(14749/125000)⟩, ⟨areaIndex (1,7,8),true,(153067/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(48851/250000)⟩, ⟨areaIndex (2,3,4),false,(134903/500000)⟩, ⟨areaIndex (0,2,5),true,(403779/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[265, 59, 14, 291, 44, 288],⟨areaIndex (2,7,9),true,(32787/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[266, 36, 290, 16, 294, 285, 41],⟨areaIndex (3,8,9),true,(39867/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[51, 281, 35, 291, 13, 23],⟨areaIndex (0,5,8),true,(134889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[52, 282, 36, 292, 15, 20],⟨areaIndex (1,5,8),true,(140079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[53, 283, 37, 293, 292, 35],⟨areaIndex (5,8,9),true,(38871/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[269, 0, 18, 294, 269],⟨areaIndex (2,8,9),false,(661831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 283, 5, 39, 301, 10, 290],⟨areaIndex (3,4,7),true,(12469/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 284, 6, 40, 65, 43, 47],⟨areaIndex (3,5,7),true,(133021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[2, 285, 7, 41, 65, 43, 47],⟨areaIndex (4,5,7),true,(138739/500000)⟩⟩, .regular ⟨.polynomial 34,[16, 288],⟨areaIndex (2,3,5),true,(358921/500000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 289],⟨areaIndex (2,4,5),true,(733053/1000000)⟩⟩, .regular ⟨.polynomial 65,[13, 35, 11],⟨areaIndex (0,2,3),true,(25043/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(25043/62500)⟩, ⟨areaIndex (2,4,5),true,(733053/1000000)⟩, ⟨areaIndex (2,3,5),true,(358921/500000)⟩,
   ⟨areaIndex (4,5,7),true,(138739/500000)⟩, ⟨areaIndex (3,5,7),true,(133021/500000)⟩, ⟨areaIndex (3,4,7),true,(12469/125000)⟩,
   ⟨areaIndex (2,8,9),false,(661831/1000000)⟩, ⟨areaIndex (5,8,9),true,(38871/250000)⟩, ⟨areaIndex (1,5,8),true,(140079/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(134889/1000000)⟩, ⟨areaIndex (3,8,9),true,(39867/250000)⟩, ⟨areaIndex (2,7,9),true,(32787/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 36,[14, 42, 303],⟨areaIndex (0,2,4),true,(431621/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 19, 292],⟨areaIndex (0,5,7),true,(173911/500000)⟩⟩,
   .regular ⟨.polynomial 73,[11, 42, 9],⟨areaIndex (0,5,9),true,(237457/500000)⟩⟩, .regular ⟨.polynomial 38,[16, 315, 15],⟨areaIndex (1,2,3),true,(399061/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 43, 307],⟨areaIndex (1,2,4),true,(445941/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 25, 296],⟨areaIndex (1,5,7),true,(193073/500000)⟩⟩,
   .regular ⟨.polynomial 0,[283, 309, 9],⟨areaIndex (2,5,7),false,(125513/250000)⟩⟩, .regular ⟨.polynomial 43,[310, 52, 24],⟨areaIndex (2,4,8),true,(164787/500000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 34, 31, 311, 285],⟨areaIndex (0,2,7),true,(93091/500000)⟩⟩, .regular ⟨.polynomial 75,[8, 310, 32, 1, 286],⟨areaIndex (0,2,8),true,(198521/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 36, 34, 313, 287],⟨areaIndex (1,2,7),true,(189779/1000000)⟩⟩, .regular ⟨.polynomial 3,[318, 37, 13, 314, 288],⟨areaIndex (2,3,7),true,(118787/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(118787/1000000)⟩, ⟨areaIndex (1,2,7),true,(189779/1000000)⟩, ⟨areaIndex (0,2,8),true,(198521/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(93091/500000)⟩, ⟨areaIndex (2,4,8),true,(164787/500000)⟩, ⟨areaIndex (2,5,7),false,(125513/250000)⟩,
   ⟨areaIndex (1,5,7),true,(193073/500000)⟩, ⟨areaIndex (1,2,4),true,(445941/1000000)⟩, ⟨areaIndex (1,2,3),true,(399061/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(237457/500000)⟩, ⟨areaIndex (0,5,7),true,(173911/500000)⟩, ⟨areaIndex (0,2,4),true,(431621/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 4,[319, 312, 317, 13, 254],⟨areaIndex (2,4,9),true,(172699/1000000)⟩⟩, .regular ⟨.polynomial 67,[13, 309, 336, 318, 35],⟨areaIndex (0,3,9),true,(179599/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 310, 328, 319, 36],⟨areaIndex (1,3,9),true,(23819/125000)⟩⟩, .regular ⟨.polynomial 47,[17, 311, 320, 313, 37],⟨areaIndex (3,5,9),true,(27949/100000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 312, 3, 314, 38],⟨areaIndex (4,5,9),true,(62441/200000)⟩⟩, .regular ⟨.polynomial 50,[40, 308, 15, 318, 10],⟨areaIndex (0,5,8),true,(69613/500000)⟩⟩,
   .regular ⟨.polynomial 51,[42, 309, 12, 319, 11],⟨areaIndex (1,5,8),true,(144323/1000000)⟩⟩, .regular ⟨.polynomial 9,[21, 310, 320, 23, 12],⟨areaIndex (3,5,8),true,(91127/500000)⟩⟩,
   .regular ⟨.polynomial 10,[21, 311, 321, 23, 13],⟨areaIndex (4,5,8),true,(18719/100000)⟩⟩, .regular ⟨.polynomial 11,[322, 64, 321, 312, 14],⟨areaIndex (5,8,9),true,(79269/500000)⟩⟩,
   .regular ⟨.polynomial 52,[48, 342, 313, 21, 323, 64, 307],⟨areaIndex (2,7,8),true,(53111/500000)⟩⟩, .regular ⟨.polynomial 19,[314, 10, 312, 24, 1, 326, 51],⟨areaIndex (5,7,9),true,(33089/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(33089/200000)⟩, ⟨areaIndex (2,7,8),true,(53111/500000)⟩, ⟨areaIndex (5,8,9),true,(79269/500000)⟩,
   ⟨areaIndex (4,5,8),true,(18719/100000)⟩, ⟨areaIndex (3,5,8),true,(91127/500000)⟩, ⟨areaIndex (1,5,8),true,(144323/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(69613/500000)⟩, ⟨areaIndex (4,5,9),true,(62441/200000)⟩, ⟨areaIndex (3,5,9),true,(27949/100000)⟩,
   ⟨areaIndex (1,3,9),true,(23819/125000)⟩, ⟨areaIndex (0,3,9),true,(179599/1000000)⟩, ⟨areaIndex (2,4,9),true,(172699/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 53,[347, 50, 29, 47, 60, 25, 266],⟨areaIndex (0,4,7),true,(162519/1000000)⟩⟩, .regular ⟨.polynomial 54,[348, 326, 41, 48, 345, 27, 302],⟨areaIndex (0,3,8),true,(34209/250000)⟩⟩,
   .regular ⟨.polynomial 74,[0, 326, 36, 49, 12, 327, 268],⟨areaIndex (0,8,9),true,(48527/250000)⟩⟩, .regular ⟨.polynomial 20,[341, 53, 32, 51, 339, 28, 269],⟨areaIndex (1,4,7),true,(83719/500000)⟩⟩,
   .regular ⟨.polynomial 55,[49, 328, 38, 52, 13, 329, 270],⟨areaIndex (1,8,9),true,(47629/200000)⟩⟩, .regular ⟨.polynomial 56,[359, 8, 53, 349, 356, 21, 316],⟨areaIndex (1,4,8),true,(2207/20000)⟩⟩,
   .regular ⟨.polynomial 71,[359, 6, 342, 27, 45, 14, 309],⟨areaIndex (0,3,7),true,(103329/1000000)⟩⟩, .regular ⟨.polynomial 23,[22, 6, 334],⟨areaIndex (0,2,4),true,(441701/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[352, 14, 11],⟨areaIndex (0,4,5),true,(52427/125000)⟩⟩, .regular ⟨.polynomial 59,[15, 51, 324],⟨areaIndex (0,5,7),true,(352159/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[23, 346, 22],⟨areaIndex (1,2,3),true,(200783/500000)⟩⟩, .regular ⟨.polynomial 60,[24, 7, 338],⟨areaIndex (1,2,4),true,(450217/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(450217/1000000)⟩, ⟨areaIndex (1,2,3),true,(200783/500000)⟩, ⟨areaIndex (0,5,7),true,(352159/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(52427/125000)⟩, ⟨areaIndex (0,2,4),true,(441701/1000000)⟩, ⟨areaIndex (0,3,7),true,(103329/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(2207/20000)⟩, ⟨areaIndex (1,8,9),true,(47629/200000)⟩, ⟨areaIndex (1,4,7),true,(83719/500000)⟩,
   ⟨areaIndex (0,8,9),true,(48527/250000)⟩, ⟨areaIndex (0,3,8),true,(34209/250000)⟩, ⟨areaIndex (0,4,7),true,(162519/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 61,[57, 17, 16],⟨areaIndex (1,3,5),true,(521981/1000000)⟩⟩, .regular ⟨.polynomial 63,[18, 57, 328],⟨areaIndex (1,5,7),true,(39039/100000)⟩⟩,
   .regular ⟨.polynomial 72,[315, 339, 17],⟨areaIndex (2,4,8),false,(29617/50000)⟩⟩, .regular ⟨.polynomial 28,[342, 16, 56],⟨areaIndex (2,4,8),true,(13297/40000)⟩⟩,
   .regular ⟨.polynomial 64,[341, 17, 331],⟨areaIndex (2,5,7),true,(146111/500000)⟩⟩, .regular ⟨.polynomial 76,[0, 317, 17],⟨areaIndex (2,7,9),false,(56581/125000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(200783/500000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (0,2,5),true,(52427/125000)⟩⟩,
   .regular ⟨.polynomial 33,[45],⟨areaIndex (2,3,4),false,(266947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[330, 24, 27, 365, 374, 359, 8],⟨areaIndex (1,3,8),true,(9877/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[331, 25, 28, 366, 61, 18, 8],⟨areaIndex (1,7,8),true,(155821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[332, 26, 29, 367, 16, 52, 51],⟨areaIndex (3,7,8),true,(30199/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(30199/250000)⟩, ⟨areaIndex (1,7,8),true,(155821/1000000)⟩, ⟨areaIndex (1,3,8),true,(9877/50000)⟩,
   ⟨areaIndex (2,3,4),false,(266947/1000000)⟩, ⟨areaIndex (0,2,5),true,(52427/125000)⟩, ⟨areaIndex (1,2,5),true,(200783/500000)⟩,
   ⟨areaIndex (2,7,9),false,(56581/125000)⟩, ⟨areaIndex (2,5,7),true,(146111/500000)⟩, ⟨areaIndex (2,4,8),true,(13297/40000)⟩,
   ⟨areaIndex (2,4,8),false,(29617/50000)⟩, ⟨areaIndex (1,5,7),true,(39039/100000)⟩, ⟨areaIndex (1,3,5),true,(521981/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[331, 36, 360, 37, 275, 38, 22],⟨areaIndex (0,7,8),true,(61371/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[332, 37, 361, 38, 19, 9, 65],⟨areaIndex (4,7,8),true,(33687/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[329, 28, 21, 31, 364, 348, 346],⟨areaIndex (3,4,8),true,(25721/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[293, 55, 10, 39, 381, 380, 378],⟨areaIndex (0,1,7),true,(112167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[329, 55, 11, 355, 20, 8],⟨areaIndex (0,2,7),true,(38527/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[330, 56, 12, 356, 17, 10],⟨areaIndex (1,2,7),true,(38717/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[331, 57, 13, 357, 361, 56],⟨areaIndex (2,3,7),true,(119203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[332, 58, 14, 358, 42, 355],⟨areaIndex (2,7,9),true,(13181/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[333, 35, 357, 16, 361, 352, 40],⟨areaIndex (3,8,9),true,(3281/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[50, 348, 34, 358, 13, 23],⟨areaIndex (0,5,8),true,(71463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[51, 349, 35, 359, 15, 20],⟨areaIndex (1,5,8),true,(146701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[52, 350, 36, 360, 335, 17],⟨areaIndex (2,8,9),false,(656911/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(656911/1000000)⟩, ⟨areaIndex (1,5,8),true,(146701/1000000)⟩, ⟨areaIndex (0,5,8),true,(71463/500000)⟩,
   ⟨areaIndex (3,8,9),true,(3281/20000)⟩, ⟨areaIndex (2,7,9),true,(13181/100000)⟩, ⟨areaIndex (2,3,7),true,(119203/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(38717/200000)⟩, ⟨areaIndex (0,2,7),true,(38527/200000)⟩, ⟨areaIndex (0,1,7),true,(112167/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(25721/250000)⟩, ⟨areaIndex (4,7,8),true,(33687/250000)⟩, ⟨areaIndex (0,7,8),true,(61371/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[53, 351, 37, 361, 360, 36],⟨areaIndex (5,8,9),true,(159203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 350, 5, 38, 368, 10, 357],⟨areaIndex (3,4,7),true,(99863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[2, 351, 6, 39, 64, 42, 46],⟨areaIndex (3,5,7),true,(273801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[3, 352, 7, 40, 64, 42, 46],⟨areaIndex (4,5,7),true,(284683/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 355],⟨areaIndex (2,3,5),true,(360323/500000)⟩⟩, .regular ⟨.polynomial 35,[15, 356],⟨areaIndex (2,4,5),true,(367299/500000)⟩⟩,
   .regular ⟨.polynomial 65,[13, 35, 11],⟨areaIndex (0,2,3),true,(415167/1000000)⟩⟩, .regular ⟨.polynomial 36,[14, 42, 370],⟨areaIndex (0,2,4),true,(224077/500000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 19, 359],⟨areaIndex (0,5,7),true,(89667/250000)⟩⟩, .regular ⟨.polynomial 73,[11, 42, 8],⟨areaIndex (0,5,9),true,(496237/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 382, 15],⟨areaIndex (1,2,3),true,(101447/250000)⟩⟩, .regular ⟨.polynomial 39,[17, 43, 374],⟨areaIndex (1,2,4),true,(454023/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(454023/1000000)⟩, ⟨areaIndex (1,2,3),true,(101447/250000)⟩, ⟨areaIndex (0,5,9),true,(496237/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(89667/250000)⟩, ⟨areaIndex (0,2,4),true,(224077/500000)⟩, ⟨areaIndex (0,2,3),true,(415167/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(367299/500000)⟩, ⟨areaIndex (2,3,5),true,(360323/500000)⟩, ⟨areaIndex (4,5,7),true,(284683/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(273801/1000000)⟩, ⟨areaIndex (3,4,7),true,(99863/1000000)⟩, ⟨areaIndex (5,8,9),true,(159203/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 77,[42, 13, 51],⟨areaIndex (1,4,5),true,(444241/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 26, 364],⟨areaIndex (1,5,7),true,(197761/500000)⟩⟩,
   .regular ⟨.polynomial 78,[15, 45, 13],⟨areaIndex (1,5,9),true,(544049/1000000)⟩⟩, .regular ⟨.polynomial 0,[352, 378, 11],⟨areaIndex (2,5,7),false,(494847/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[379, 53, 26],⟨areaIndex (2,4,8),true,(33397/100000)⟩⟩, .regular ⟨.polynomial 79,[407, 4, 404, 5, 358],⟨areaIndex (0,1,4),true,(108959/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 37, 34, 381, 355],⟨areaIndex (0,2,7),true,(48699/250000)⟩⟩, .regular ⟨.polynomial 75,[11, 380, 35, 2, 356],⟨areaIndex (0,2,8),true,(208303/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 39, 37, 383, 357],⟨areaIndex (1,2,7),true,(194859/1000000)⟩⟩, .regular ⟨.polynomial 3,[388, 40, 16, 384, 358],⟨areaIndex (2,3,7),true,(59751/500000)⟩⟩,
   .regular ⟨.polynomial 4,[389, 382, 387, 16, 324],⟨areaIndex (2,4,9),true,(172857/1000000)⟩⟩, .regular ⟨.polynomial 67,[16, 379, 406, 388, 38],⟨areaIndex (0,3,9),true,(186567/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(186567/1000000)⟩, ⟨areaIndex (2,4,9),true,(172857/1000000)⟩, ⟨areaIndex (2,3,7),true,(59751/500000)⟩,
   ⟨areaIndex (1,2,7),true,(194859/1000000)⟩, ⟨areaIndex (0,2,8),true,(208303/1000000)⟩, ⟨areaIndex (0,2,7),true,(48699/250000)⟩,
   ⟨areaIndex (0,1,4),true,(108959/1000000)⟩, ⟨areaIndex (2,4,8),true,(33397/100000)⟩, ⟨areaIndex (2,5,7),false,(494847/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(544049/1000000)⟩, ⟨areaIndex (1,5,7),true,(197761/500000)⟩, ⟨areaIndex (1,4,5),true,(444241/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 46,[13, 380, 398, 389, 39],⟨areaIndex (1,3,9),true,(24367/125000)⟩⟩, .regular ⟨.polynomial 47,[20, 381, 390, 383, 40],⟨areaIndex (3,5,9),true,(283461/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 382, 3, 384, 41],⟨areaIndex (4,5,9),true,(158071/500000)⟩⟩, .regular ⟨.polynomial 50,[43, 378, 18, 388, 11],⟨areaIndex (0,5,8),true,(14623/100000)⟩⟩,
   .regular ⟨.polynomial 51,[45, 379, 14, 389, 12],⟨areaIndex (1,5,8),true,(74901/500000)⟩⟩, .regular ⟨.polynomial 9,[24, 380, 390, 26, 13],⟨areaIndex (3,5,8),true,(186893/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[24, 381, 391, 26, 14],⟨areaIndex (4,5,8),true,(4789/25000)⟩⟩, .regular ⟨.polynomial 11,[392, 67, 391, 382, 15],⟨areaIndex (5,8,9),true,(161521/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[51, 412, 383, 24, 393, 67, 377],⟨areaIndex (2,7,8),true,(109521/1000000)⟩⟩, .regular ⟨.polynomial 19,[384, 10, 382, 27, 1, 396, 54],⟨areaIndex (5,7,9),true,(167833/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[417, 53, 32, 50, 63, 28, 336],⟨areaIndex (0,4,7),true,(168643/1000000)⟩⟩, .regular ⟨.polynomial 54,[418, 396, 44, 51, 415, 30, 372],⟨areaIndex (0,3,8),true,(69547/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(69547/500000)⟩, ⟨areaIndex (0,4,7),true,(168643/1000000)⟩, ⟨areaIndex (5,7,9),true,(167833/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(109521/1000000)⟩, ⟨areaIndex (5,8,9),true,(161521/1000000)⟩, ⟨areaIndex (4,5,8),true,(4789/25000)⟩,
   ⟨areaIndex (3,5,8),true,(186893/1000000)⟩, ⟨areaIndex (1,5,8),true,(74901/500000)⟩, ⟨areaIndex (0,5,8),true,(14623/100000)⟩,
   ⟨areaIndex (4,5,9),true,(158071/500000)⟩, ⟨areaIndex (3,5,9),true,(283461/1000000)⟩, ⟨areaIndex (1,3,9),true,(24367/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 74,[0, 396, 39, 52, 12, 397, 338],⟨areaIndex (0,8,9),true,(201419/1000000)⟩⟩, .regular ⟨.polynomial 20,[411, 56, 35, 54, 409, 31, 339],⟨areaIndex (1,4,7),true,(84537/500000)⟩⟩,
   .regular ⟨.polynomial 55,[52, 398, 41, 55, 13, 399, 340],⟨areaIndex (1,8,9),true,(243769/1000000)⟩⟩, .regular ⟨.polynomial 71,[428, 5, 411, 29, 47, 13, 378],⟨areaIndex (0,3,7),true,(106249/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[22, 8, 420, 25, 327, 13, 384],⟨areaIndex (1,4,8),true,(7079/62500)⟩⟩, .regular ⟨.polynomial 23,[22, 6, 404],⟨areaIndex (0,2,4),true,(456439/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[422, 14, 11],⟨areaIndex (0,4,5),true,(43079/100000)⟩⟩, .regular ⟨.polynomial 59,[15, 54, 394],⟨areaIndex (0,5,7),true,(90493/250000)⟩⟩,
   .regular ⟨.polynomial 25,[23, 416, 22],⟨areaIndex (1,2,3),true,(407361/1000000)⟩⟩, .regular ⟨.polynomial 60,[24, 7, 408],⟨areaIndex (1,2,4),true,(456933/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[60, 17, 16],⟨areaIndex (1,3,5),true,(106847/200000)⟩⟩, .regular ⟨.polynomial 63,[18, 60, 398],⟨areaIndex (1,5,7),true,(398623/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(398623/1000000)⟩, ⟨areaIndex (1,3,5),true,(106847/200000)⟩, ⟨areaIndex (1,2,4),true,(456933/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(407361/1000000)⟩, ⟨areaIndex (0,5,7),true,(90493/250000)⟩, ⟨areaIndex (0,4,5),true,(43079/100000)⟩,
   ⟨areaIndex (0,2,4),true,(456439/1000000)⟩, ⟨areaIndex (1,4,8),true,(7079/62500)⟩, ⟨areaIndex (0,3,7),true,(106249/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(243769/1000000)⟩, ⟨areaIndex (1,4,7),true,(84537/500000)⟩, ⟨areaIndex (0,8,9),true,(201419/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 72,[385, 409, 17],⟨areaIndex (2,4,8),false,(58797/100000)⟩⟩, .regular ⟨.polynomial 28,[412, 16, 59],⟨areaIndex (2,4,8),true,(337269/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[411, 17, 401],⟨areaIndex (2,5,7),true,(295521/1000000)⟩⟩, .regular ⟨.polynomial 76,[0, 387, 17],⟨areaIndex (2,7,9),false,(446961/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(407361/1000000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (0,2,5),true,(43079/100000)⟩⟩,
   .regular ⟨.polynomial 33,[48],⟨areaIndex (2,3,4),false,(132701/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[400, 24, 27, 435, 444, 429, 8],⟨areaIndex (1,3,8),true,(99519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[401, 25, 28, 436, 64, 18, 8],⟨areaIndex (1,7,8),true,(157767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[402, 26, 29, 437, 17, 55, 54],⟨areaIndex (3,7,8),true,(122557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[401, 36, 430, 37, 345, 38, 22],⟨areaIndex (0,7,8),true,(124963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[402, 37, 431, 38, 18, 9, 68],⟨areaIndex (4,7,8),true,(1701/12500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(1701/12500)⟩, ⟨areaIndex (0,7,8),true,(124963/1000000)⟩, ⟨areaIndex (3,7,8),true,(122557/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(157767/1000000)⟩, ⟨areaIndex (1,3,8),true,(99519/500000)⟩, ⟨areaIndex (2,3,4),false,(132701/500000)⟩,
   ⟨areaIndex (0,2,5),true,(43079/100000)⟩, ⟨areaIndex (1,2,5),true,(407361/1000000)⟩, ⟨areaIndex (2,7,9),false,(446961/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(295521/1000000)⟩, ⟨areaIndex (2,4,8),true,(337269/1000000)⟩, ⟨areaIndex (2,4,8),false,(58797/100000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[399, 28, 21, 31, 434, 418, 416],⟨areaIndex (3,4,8),true,(10307/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[363, 58, 10, 39, 451, 450, 448],⟨areaIndex (0,1,7),true,(112383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[399, 58, 11, 425, 20, 8],⟨areaIndex (0,2,7),true,(200509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[400, 59, 12, 426, 17, 10],⟨areaIndex (1,2,7),true,(198179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[401, 60, 13, 427, 431, 59],⟨areaIndex (2,3,7),true,(7499/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[402, 61, 14, 428, 42, 425],⟨areaIndex (2,7,9),true,(33129/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[403, 62, 15, 429, 403],⟨areaIndex (4,5,7),false,(484009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[404, 36, 428, 17, 432, 423, 41],⟨areaIndex (3,8,9),true,(166621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[52, 419, 35, 429, 14, 24],⟨areaIndex (0,5,8),true,(148989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[53, 420, 36, 430, 16, 21],⟨areaIndex (1,5,8),true,(75737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[54, 421, 37, 431, 406, 18],⟨areaIndex (2,8,9),false,(81519/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[55, 422, 38, 432, 431, 37],⟨areaIndex (5,8,9),true,(16197/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(16197/100000)⟩, ⟨areaIndex (2,8,9),false,(81519/125000)⟩, ⟨areaIndex (1,5,8),true,(75737/500000)⟩,
   ⟨areaIndex (0,5,8),true,(148989/1000000)⟩, ⟨areaIndex (3,8,9),true,(166621/1000000)⟩, ⟨areaIndex (4,5,7),false,(484009/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(33129/250000)⟩, ⟨areaIndex (2,3,7),true,(7499/62500)⟩, ⟨areaIndex (1,2,7),true,(198179/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(200509/1000000)⟩, ⟨areaIndex (0,1,7),true,(112383/1000000)⟩, ⟨areaIndex (3,4,8),true,(10307/100000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 421, 6, 39, 439, 11, 428],⟨areaIndex (3,4,7),true,(99961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[2, 422, 7, 40, 68, 43, 47],⟨areaIndex (3,5,7),true,(139613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[3, 423, 8, 41, 68, 43, 47],⟨areaIndex (4,5,7),true,(289921/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 426],⟨areaIndex (2,3,5),true,(722407/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 427],⟨areaIndex (2,4,5),true,(73593/100000)⟩⟩, .regular ⟨.polynomial 65,[14, 37, 12],⟨areaIndex (0,2,3),true,(213371/500000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 43, 441],⟨areaIndex (0,2,4),true,(57769/125000)⟩⟩, .regular ⟨.polynomial 66,[459, 10, 48],⟨areaIndex (0,4,5),true,(433549/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 21, 431],⟨areaIndex (0,5,7),true,(45869/125000)⟩⟩, .regular ⟨.polynomial 73,[12, 44, 9],⟨areaIndex (0,5,9),true,(256189/500000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 454, 17],⟨areaIndex (1,2,3),true,(411163/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 45, 446],⟨areaIndex (1,2,4),true,(460253/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(460253/1000000)⟩, ⟨areaIndex (1,2,3),true,(411163/1000000)⟩, ⟨areaIndex (0,5,9),true,(256189/500000)⟩,
   ⟨areaIndex (0,5,7),true,(45869/125000)⟩, ⟨areaIndex (0,4,5),true,(433549/1000000)⟩, ⟨areaIndex (0,2,4),true,(57769/125000)⟩,
   ⟨areaIndex (0,2,3),true,(213371/500000)⟩, ⟨areaIndex (2,4,5),true,(73593/100000)⟩, ⟨areaIndex (2,3,5),true,(722407/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(289921/1000000)⟩, ⟨areaIndex (3,5,7),true,(139613/500000)⟩, ⟨areaIndex (3,4,7),true,(99961/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 77,[43, 14, 53],⟨areaIndex (1,4,5),true,(228149/500000)⟩⟩, .regular ⟨.polynomial 41,[15, 28, 436],⟨areaIndex (1,5,7),true,(402241/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[16, 47, 14],⟨areaIndex (1,5,9),true,(557213/1000000)⟩⟩, .regular ⟨.polynomial 0,[424, 450, 12],⟨areaIndex (2,5,7),false,(489609/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[451, 55, 28],⟨areaIndex (2,4,8),true,(338601/1000000)⟩⟩, .regular ⟨.polynomial 79,[479, 4, 476, 5, 430],⟨areaIndex (0,1,4),true,(111177/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 39, 36, 453, 427],⟨areaIndex (0,2,7),true,(50611/250000)⟩⟩, .regular ⟨.polynomial 75,[12, 452, 37, 2, 428],⟨areaIndex (0,2,8),true,(43287/200000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 41, 39, 455, 429],⟨areaIndex (1,2,7),true,(24913/125000)⟩⟩, .regular ⟨.polynomial 3,[460, 42, 17, 456, 430],⟨areaIndex (2,3,7),true,(30043/250000)⟩⟩,
   .regular ⟨.polynomial 4,[461, 454, 459, 17, 396],⟨areaIndex (2,4,9),true,(86497/500000)⟩⟩, .regular ⟨.polynomial 67,[17, 451, 478, 460, 40],⟨areaIndex (0,3,9),true,(191709/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(191709/1000000)⟩, ⟨areaIndex (2,4,9),true,(86497/500000)⟩, ⟨areaIndex (2,3,7),true,(30043/250000)⟩,
   ⟨areaIndex (1,2,7),true,(24913/125000)⟩, ⟨areaIndex (0,2,8),true,(43287/200000)⟩, ⟨areaIndex (0,2,7),true,(50611/250000)⟩,
   ⟨areaIndex (0,1,4),true,(111177/1000000)⟩, ⟨areaIndex (2,4,8),true,(338601/1000000)⟩, ⟨areaIndex (2,5,7),false,(489609/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(557213/1000000)⟩, ⟨areaIndex (1,5,7),true,(402241/1000000)⟩, ⟨areaIndex (1,4,5),true,(228149/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 46,[13, 452, 470, 461, 41],⟨areaIndex (1,3,9),true,(39591/200000)⟩⟩, .regular ⟨.polynomial 47,[21, 453, 462, 455, 42],⟨areaIndex (3,5,9),true,(8929/31250)⟩⟩,
   .regular ⟨.polynomial 81,[18, 25, 63, 456, 31],⟨areaIndex (0,3,4),true,(121943/1000000)⟩⟩, .regular ⟨.polynomial 49,[22, 455, 4, 457, 44],⟨areaIndex (4,5,9),true,(318497/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[46, 451, 19, 461, 12],⟨areaIndex (0,5,8),true,(151529/1000000)⟩⟩, .regular ⟨.polynomial 51,[48, 452, 15, 462, 13],⟨areaIndex (1,5,8),true,(153781/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[26, 453, 463, 28, 14],⟨areaIndex (3,5,8),true,(190257/1000000)⟩⟩, .regular ⟨.polynomial 10,[26, 454, 464, 28, 15],⟨areaIndex (4,5,8),true,(194857/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[465, 70, 464, 455, 16],⟨areaIndex (5,8,9),true,(163703/1000000)⟩⟩, .regular ⟨.polynomial 52,[54, 485, 456, 26, 466, 70, 450],⟨areaIndex (2,7,8),true,(56181/500000)⟩⟩,
   .regular ⟨.polynomial 19,[457, 11, 455, 29, 1, 469, 57],⟨areaIndex (5,7,9),true,(84829/500000)⟩⟩, .regular ⟨.polynomial 53,[8, 56, 34, 53, 67, 30, 409],⟨areaIndex (0,4,7),true,(86709/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(86709/500000)⟩, ⟨areaIndex (5,7,9),true,(84829/500000)⟩, ⟨areaIndex (2,7,8),true,(56181/500000)⟩,
   ⟨areaIndex (5,8,9),true,(163703/1000000)⟩, ⟨areaIndex (4,5,8),true,(194857/1000000)⟩, ⟨areaIndex (3,5,8),true,(190257/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(153781/1000000)⟩, ⟨areaIndex (0,5,8),true,(151529/1000000)⟩, ⟨areaIndex (4,5,9),true,(318497/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(121943/1000000)⟩, ⟨areaIndex (3,5,9),true,(8929/31250)⟩, ⟨areaIndex (1,3,9),true,(39591/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 54,[9, 469, 47, 54, 488, 32, 445],⟨areaIndex (0,3,8),true,(35221/250000)⟩⟩, .regular ⟨.polynomial 74,[0, 469, 41, 55, 13, 470, 411],⟨areaIndex (0,8,9),true,(103297/500000)⟩⟩,
   .regular ⟨.polynomial 20,[484, 59, 37, 57, 482, 33, 412],⟨areaIndex (1,4,7),true,(42613/250000)⟩⟩, .regular ⟨.polynomial 55,[55, 471, 43, 58, 14, 472, 413],⟨areaIndex (1,8,9),true,(247427/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[501, 5, 484, 30, 50, 14, 451],⟨areaIndex (0,3,7),true,(108399/1000000)⟩⟩, .regular ⟨.polynomial 80,[23, 8, 493, 26, 400, 13, 457],⟨areaIndex (1,4,8),true,(57803/500000)⟩⟩,
   .regular ⟨.polynomial 23,[23, 6, 477],⟨areaIndex (0,2,4),true,(234431/500000)⟩⟩, .regular ⟨.polynomial 24,[495, 14, 11],⟨areaIndex (0,4,5),true,(219693/500000)⟩⟩,
   .regular ⟨.polynomial 59,[15, 57, 467],⟨areaIndex (0,5,7),true,(92373/250000)⟩⟩, .regular ⟨.polynomial 25,[24, 489, 23],⟨areaIndex (1,2,3),true,(103119/250000)⟩⟩,
   .regular ⟨.polynomial 60,[25, 7, 481],⟨areaIndex (1,2,4),true,(115689/250000)⟩⟩, .regular ⟨.polynomial 61,[63, 17, 16],⟨areaIndex (1,3,5),true,(135769/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(135769/250000)⟩, ⟨areaIndex (1,2,4),true,(115689/250000)⟩, ⟨areaIndex (1,2,3),true,(103119/250000)⟩,
   ⟨areaIndex (0,5,7),true,(92373/250000)⟩, ⟨areaIndex (0,4,5),true,(219693/500000)⟩, ⟨areaIndex (0,2,4),true,(234431/500000)⟩,
   ⟨areaIndex (1,4,8),true,(57803/500000)⟩, ⟨areaIndex (0,3,7),true,(108399/1000000)⟩, ⟨areaIndex (1,8,9),true,(247427/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(42613/250000)⟩, ⟨areaIndex (0,8,9),true,(103297/500000)⟩, ⟨areaIndex (0,3,8),true,(35221/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 63,[18, 63, 471],⟨areaIndex (1,5,7),true,(101137/250000)⟩⟩, .regular ⟨.polynomial 72,[458, 482, 17],⟨areaIndex (2,4,8),false,(584673/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[485, 16, 62],⟨areaIndex (2,4,8),true,(170721/500000)⟩⟩, .regular ⟨.polynomial 64,[484, 17, 474],⟨areaIndex (2,5,7),true,(149181/500000)⟩⟩,
   .regular ⟨.polynomial 76,[0, 460, 17],⟨areaIndex (2,7,9),false,(88459/200000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(103119/250000)⟩⟩,
   .regular ⟨.polynomial 31,[10],⟨areaIndex (0,2,5),true,(219693/500000)⟩⟩, .regular ⟨.polynomial 33,[50],⟨areaIndex (2,3,4),false,(26407/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[473, 24, 27, 508, 517, 502, 8],⟨areaIndex (1,3,8),true,(200119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[474, 25, 28, 509, 67, 18, 8],⟨areaIndex (1,7,8),true,(159299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[475, 26, 29, 510, 17, 57, 56],⟨areaIndex (3,7,8),true,(2477/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[474, 37, 503, 38, 418, 39, 22],⟨areaIndex (0,7,8),true,(126823/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(126823/1000000)⟩, ⟨areaIndex (3,7,8),true,(2477/20000)⟩, ⟨areaIndex (1,7,8),true,(159299/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(200119/1000000)⟩, ⟨areaIndex (2,3,4),false,(26407/100000)⟩, ⟨areaIndex (0,2,5),true,(219693/500000)⟩,
   ⟨areaIndex (1,2,5),true,(103119/250000)⟩, ⟨areaIndex (2,7,9),false,(88459/200000)⟩, ⟨areaIndex (2,5,7),true,(149181/500000)⟩,
   ⟨areaIndex (2,4,8),true,(170721/500000)⟩, ⟨areaIndex (2,4,8),false,(584673/1000000)⟩, ⟨areaIndex (1,5,7),true,(101137/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[475, 38, 504, 39, 18, 9, 71],⟨areaIndex (4,7,8),true,(137183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[472, 28, 21, 31, 507, 491, 489],⟨areaIndex (3,4,8),true,(51603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[436, 60, 10, 40, 524, 523, 521],⟨areaIndex (0,1,7),true,(11257/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[472, 60, 11, 498, 20, 8],⟨areaIndex (0,2,7),true,(5179/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[473, 61, 12, 499, 17, 10],⟨areaIndex (1,2,7),true,(50551/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[474, 62, 13, 500, 504, 61],⟨areaIndex (2,3,7),true,(120587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[475, 63, 14, 501, 43, 498],⟨areaIndex (2,7,9),true,(66563/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[476, 64, 15, 502, 476],⟨areaIndex (4,5,7),false,(30073/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[477, 36, 501, 17, 505, 496, 42],⟨areaIndex (3,8,9),true,(168419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[53, 492, 35, 502, 14, 24],⟨areaIndex (0,5,8),true,(38411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[54, 493, 36, 503, 16, 21],⟨areaIndex (1,5,8),true,(155191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[55, 494, 37, 504, 479, 18],⟨areaIndex (2,8,9),false,(81063/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(81063/125000)⟩, ⟨areaIndex (1,5,8),true,(155191/1000000)⟩, ⟨areaIndex (0,5,8),true,(38411/250000)⟩,
   ⟨areaIndex (3,8,9),true,(168419/1000000)⟩, ⟨areaIndex (4,5,7),false,(30073/62500)⟩, ⟨areaIndex (2,7,9),true,(66563/500000)⟩,
   ⟨areaIndex (2,3,7),true,(120587/1000000)⟩, ⟨areaIndex (1,2,7),true,(50551/250000)⟩, ⟨areaIndex (0,2,7),true,(5179/25000)⟩,
   ⟨areaIndex (0,1,7),true,(11257/100000)⟩, ⟨areaIndex (3,4,8),true,(51603/500000)⟩, ⟨areaIndex (4,7,8),true,(137183/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[56, 495, 38, 505, 504, 37],⟨areaIndex (5,8,9),true,(164049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 494, 6, 39, 512, 11, 501],⟨areaIndex (3,4,7),true,(50019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[2, 495, 7, 40, 70, 43, 48],⟨areaIndex (3,5,7),true,(35389/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[3, 496, 8, 41, 70, 43, 47],⟨areaIndex (4,5,7),true,(18367/62500)⟩⟩,
   .regular ⟨.polynomial 34,[17, 499],⟨areaIndex (2,3,5),true,(7237/10000)⟩⟩, .regular ⟨.polynomial 35,[16, 500],⟨areaIndex (2,4,5),true,(737033/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[14, 37, 12],⟨areaIndex (0,2,3),true,(218073/500000)⟩⟩, .regular ⟨.polynomial 36,[15, 43, 514],⟨areaIndex (0,2,4),true,(236789/500000)⟩⟩,
   .regular ⟨.polynomial 66,[532, 10, 48],⟨areaIndex (0,4,5),true,(441501/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 21, 504],⟨areaIndex (0,5,7),true,(373467/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[12, 44, 9],⟨areaIndex (0,5,9),true,(524287/1000000)⟩⟩, .regular ⟨.polynomial 38,[18, 527, 17],⟨areaIndex (1,2,3),true,(415791/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(415791/1000000)⟩, ⟨areaIndex (0,5,9),true,(524287/1000000)⟩, ⟨areaIndex (0,5,7),true,(373467/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(441501/1000000)⟩, ⟨areaIndex (0,2,4),true,(236789/500000)⟩, ⟨areaIndex (0,2,3),true,(218073/500000)⟩,
   ⟨areaIndex (2,4,5),true,(737033/1000000)⟩, ⟨areaIndex (2,3,5),true,(7237/10000)⟩, ⟨areaIndex (4,5,7),true,(18367/62500)⟩,
   ⟨areaIndex (3,5,7),true,(35389/125000)⟩, ⟨areaIndex (3,4,7),true,(50019/500000)⟩, ⟨areaIndex (5,8,9),true,(164049/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 39,[19, 45, 519],⟨areaIndex (1,2,4),true,(58207/125000)⟩⟩, .regular ⟨.polynomial 77,[43, 14, 53],⟨areaIndex (1,4,5),true,(232827/500000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 28, 509],⟨areaIndex (1,5,7),true,(40749/100000)⟩⟩, .regular ⟨.polynomial 78,[16, 47, 14],⟨areaIndex (1,5,9),true,(566667/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[497, 523, 12],⟨areaIndex (2,5,7),false,(242829/500000)⟩⟩, .regular ⟨.polynomial 43,[524, 55, 28],⟨areaIndex (2,4,8),true,(68509/200000)⟩⟩,
   .regular ⟨.polynomial 79,[552, 4, 549, 5, 503],⟨areaIndex (0,1,4),true,(112967/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 39, 36, 526, 500],⟨areaIndex (0,2,7),true,(52193/250000)⟩⟩,
   .regular ⟨.polynomial 75,[12, 525, 37, 2, 501],⟨areaIndex (0,2,8),true,(111487/500000)⟩⟩, .regular ⟨.polynomial 45,[8, 41, 39, 528, 502],⟨areaIndex (1,2,7),true,(40639/200000)⟩⟩,
   .regular ⟨.polynomial 3,[533, 42, 17, 529, 503],⟨areaIndex (2,3,7),true,(4829/40000)⟩⟩, .regular ⟨.polynomial 4,[534, 527, 532, 17, 469],⟨areaIndex (2,4,9),true,(173107/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(173107/1000000)⟩, ⟨areaIndex (2,3,7),true,(4829/40000)⟩, ⟨areaIndex (1,2,7),true,(40639/200000)⟩,
   ⟨areaIndex (0,2,8),true,(111487/500000)⟩, ⟨areaIndex (0,2,7),true,(52193/250000)⟩, ⟨areaIndex (0,1,4),true,(112967/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(68509/200000)⟩, ⟨areaIndex (2,5,7),false,(242829/500000)⟩, ⟨areaIndex (1,5,9),true,(566667/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(40749/100000)⟩, ⟨areaIndex (1,4,5),true,(232827/500000)⟩, ⟨areaIndex (1,2,4),true,(58207/125000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 67,[17, 524, 69, 533, 40],⟨areaIndex (0,3,9),true,(196547/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 525, 543, 534, 41],⟨areaIndex (1,3,9),true,(200583/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[21, 526, 535, 528, 42],⟨areaIndex (3,5,9),true,(35953/125000)⟩⟩, .regular ⟨.polynomial 81,[18, 25, 63, 529, 31],⟨areaIndex (0,3,4),true,(125309/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[22, 528, 4, 530, 44],⟨areaIndex (4,5,9),true,(80133/250000)⟩⟩, .regular ⟨.polynomial 50,[46, 524, 19, 534, 12],⟨areaIndex (0,5,8),true,(31131/200000)⟩⟩,
   .regular ⟨.polynomial 51,[48, 525, 15, 535, 13],⟨areaIndex (1,5,8),true,(157017/1000000)⟩⟩, .regular ⟨.polynomial 9,[26, 526, 536, 28, 14],⟨areaIndex (3,5,8),true,(192797/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 527, 537, 28, 15],⟨areaIndex (4,5,8),true,(19741/100000)⟩⟩, .regular ⟨.polynomial 11,[538, 70, 537, 528, 16],⟨areaIndex (5,8,9),true,(20673/125000)⟩⟩,
   .regular ⟨.polynomial 52,[54, 558, 529, 26, 539, 70, 523],⟨areaIndex (2,7,8),true,(7167/62500)⟩⟩, .regular ⟨.polynomial 19,[530, 11, 528, 29, 1, 542, 57],⟨areaIndex (5,7,9),true,(42769/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(42769/250000)⟩, ⟨areaIndex (2,7,8),true,(7167/62500)⟩, ⟨areaIndex (5,8,9),true,(20673/125000)⟩,
   ⟨areaIndex (4,5,8),true,(19741/100000)⟩, ⟨areaIndex (3,5,8),true,(192797/1000000)⟩, ⟨areaIndex (1,5,8),true,(157017/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(31131/200000)⟩, ⟨areaIndex (4,5,9),true,(80133/250000)⟩, ⟨areaIndex (0,3,4),true,(125309/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(35953/125000)⟩, ⟨areaIndex (1,3,9),true,(200583/1000000)⟩, ⟨areaIndex (0,3,9),true,(196547/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 53,[8, 56, 34, 53, 67, 30, 482],⟨areaIndex (0,4,7),true,(22221/125000)⟩⟩, .regular ⟨.polynomial 54,[9, 542, 47, 54, 561, 32, 518],⟨areaIndex (0,3,8),true,(28493/200000)⟩⟩,
   .regular ⟨.polynomial 74,[0, 542, 41, 55, 13, 543, 484],⟨areaIndex (0,8,9),true,(843/4000)⟩⟩, .regular ⟨.polynomial 20,[557, 59, 37, 57, 555, 33, 485],⟨areaIndex (1,4,7),true,(85823/500000)⟩⟩,
   .regular ⟨.polynomial 55,[55, 544, 43, 58, 14, 545, 486],⟨areaIndex (1,8,9),true,(250281/1000000)⟩⟩, .regular ⟨.polynomial 71,[574, 5, 557, 30, 50, 14, 524],⟨areaIndex (0,3,7),true,(110031/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[23, 8, 566, 26, 473, 13, 530],⟨areaIndex (1,4,8),true,(58693/500000)⟩⟩, .regular ⟨.polynomial 23,[23, 6, 550],⟨areaIndex (0,2,4),true,(23977/50000)⟩⟩,
   .regular ⟨.polynomial 24,[568, 14, 11],⟨areaIndex (0,4,5),true,(89213/200000)⟩⟩, .regular ⟨.polynomial 59,[15, 57, 540],⟨areaIndex (0,5,7),true,(187739/500000)⟩⟩,
   .regular ⟨.polynomial 25,[24, 562, 23],⟨areaIndex (1,2,3),true,(10423/25000)⟩⟩, .regular ⟨.polynomial 60,[25, 7, 554],⟨areaIndex (1,2,4),true,(467841/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(467841/1000000)⟩, ⟨areaIndex (1,2,3),true,(10423/25000)⟩, ⟨areaIndex (0,5,7),true,(187739/500000)⟩,
   ⟨areaIndex (0,4,5),true,(89213/200000)⟩, ⟨areaIndex (0,2,4),true,(23977/50000)⟩, ⟨areaIndex (1,4,8),true,(58693/500000)⟩,
   ⟨areaIndex (0,3,7),true,(110031/1000000)⟩, ⟨areaIndex (1,8,9),true,(250281/1000000)⟩, ⟨areaIndex (1,4,7),true,(85823/500000)⟩,
   ⟨areaIndex (0,8,9),true,(843/4000)⟩, ⟨areaIndex (0,3,8),true,(28493/200000)⟩, ⟨areaIndex (0,4,7),true,(22221/125000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 61,[63, 17, 16],⟨areaIndex (1,3,5),true,(549933/1000000)⟩⟩, .regular ⟨.polynomial 63,[18, 63, 544],⟨areaIndex (1,5,7),true,(102329/250000)⟩⟩,
   .regular ⟨.polynomial 72,[531, 555, 17],⟨areaIndex (2,4,8),false,(14553/25000)⟩⟩, .regular ⟨.polynomial 28,[558, 16, 62],⟨areaIndex (2,4,8),true,(68971/200000)⟩⟩,
   .regular ⟨.polynomial 64,[557, 17, 547],⟨areaIndex (2,5,7),true,(4698/15625)⟩⟩, .regular ⟨.polynomial 76,[0, 533, 17],⟨areaIndex (2,7,9),false,(438567/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(10423/25000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (0,2,5),true,(89213/200000)⟩⟩,
   .regular ⟨.polynomial 33,[50],⟨areaIndex (2,3,4),false,(262967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[546, 24, 27, 581, 590, 575, 8],⟨areaIndex (1,3,8),true,(100479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[547, 25, 28, 582, 67, 18, 8],⟨areaIndex (1,7,8),true,(160559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[548, 26, 29, 583, 17, 57, 56],⟨areaIndex (3,7,8),true,(124817/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(124817/1000000)⟩, ⟨areaIndex (1,7,8),true,(160559/1000000)⟩, ⟨areaIndex (1,3,8),true,(100479/500000)⟩,
   ⟨areaIndex (2,3,4),false,(262967/1000000)⟩, ⟨areaIndex (0,2,5),true,(89213/200000)⟩, ⟨areaIndex (1,2,5),true,(10423/25000)⟩,
   ⟨areaIndex (2,7,9),false,(438567/1000000)⟩, ⟨areaIndex (2,5,7),true,(4698/15625)⟩, ⟨areaIndex (2,4,8),true,(68971/200000)⟩,
   ⟨areaIndex (2,4,8),false,(14553/25000)⟩, ⟨areaIndex (1,5,7),true,(102329/250000)⟩, ⟨areaIndex (1,3,5),true,(549933/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[547, 37, 576, 38, 491, 39, 22],⟨areaIndex (0,7,8),true,(32099/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[548, 38, 577, 39, 18, 9, 71],⟨areaIndex (4,7,8),true,(27611/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[545, 28, 21, 31, 580, 564, 562],⟨areaIndex (3,4,8),true,(103311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[509, 60, 10, 40, 597, 596, 594],⟨areaIndex (0,1,7),true,(112721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[545, 60, 11, 571, 20, 8],⟨areaIndex (0,2,7),true,(212793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[546, 61, 12, 572, 17, 10],⟨areaIndex (1,2,7),true,(41131/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[547, 62, 13, 573, 577, 61],⟨areaIndex (2,3,7),true,(60531/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[548, 63, 14, 574, 43, 571],⟨areaIndex (2,7,9),true,(133623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[549, 64, 15, 575, 549],⟨areaIndex (4,5,7),false,(239429/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[550, 36, 574, 17, 578, 569, 42],⟨areaIndex (3,8,9),true,(84961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[53, 565, 35, 575, 14, 24],⟨areaIndex (0,5,8),true,(157319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[54, 566, 36, 576, 16, 21],⟨areaIndex (1,5,8),true,(79109/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(79109/500000)⟩, ⟨areaIndex (0,5,8),true,(157319/1000000)⟩, ⟨areaIndex (3,8,9),true,(84961/500000)⟩,
   ⟨areaIndex (4,5,7),false,(239429/500000)⟩, ⟨areaIndex (2,7,9),true,(133623/1000000)⟩, ⟨areaIndex (2,3,7),true,(60531/500000)⟩,
   ⟨areaIndex (1,2,7),true,(41131/200000)⟩, ⟨areaIndex (0,2,7),true,(212793/1000000)⟩, ⟨areaIndex (0,1,7),true,(112721/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(103311/1000000)⟩, ⟨areaIndex (4,7,8),true,(27611/200000)⟩, ⟨areaIndex (0,7,8),true,(32099/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[55, 567, 37, 577, 552, 18],⟨areaIndex (2,8,9),false,(32283/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[56, 568, 38, 578, 577, 37],⟨areaIndex (5,8,9),true,(33131/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 567, 6, 39, 585, 11, 574],⟨areaIndex (3,4,7),true,(50049/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[2, 568, 7, 40, 70, 43, 48],⟨areaIndex (3,5,7),true,(286109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[3, 569, 8, 41, 70, 43, 47],⟨areaIndex (4,5,7),true,(297003/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 572],⟨areaIndex (2,3,5),true,(724667/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 573],⟨areaIndex (2,4,5),true,(147581/200000)⟩⟩, .regular ⟨.polynomial 65,[14, 37, 12],⟨areaIndex (0,2,3),true,(221943/500000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 43, 587],⟨areaIndex (0,2,4),true,(483561/1000000)⟩⟩, .regular ⟨.polynomial 66,[605, 10, 48],⟨areaIndex (0,4,5),true,(447729/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 21, 577],⟨areaIndex (0,5,7),true,(75743/200000)⟩⟩, .regular ⟨.polynomial 73,[12, 44, 9],⟨areaIndex (0,5,9),true,(133431/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(133431/250000)⟩, ⟨areaIndex (0,5,7),true,(75743/200000)⟩, ⟨areaIndex (0,4,5),true,(447729/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(483561/1000000)⟩, ⟨areaIndex (0,2,3),true,(221943/500000)⟩, ⟨areaIndex (2,4,5),true,(147581/200000)⟩,
   ⟨areaIndex (2,3,5),true,(724667/1000000)⟩, ⟨areaIndex (4,5,7),true,(297003/1000000)⟩, ⟨areaIndex (3,5,7),true,(286109/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(50049/500000)⟩, ⟨areaIndex (5,8,9),true,(33131/200000)⟩, ⟨areaIndex (2,8,9),false,(32283/50000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 38,[18, 600, 17],⟨areaIndex (1,2,3),true,(419717/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 45, 592],⟨areaIndex (1,2,4),true,(470301/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[43, 14, 53],⟨areaIndex (1,4,5),true,(236507/500000)⟩⟩, .regular ⟨.polynomial 41,[15, 28, 582],⟨areaIndex (1,5,7),true,(411777/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[16, 47, 14],⟨areaIndex (1,5,9),true,(287077/500000)⟩⟩, .regular ⟨.polynomial 0,[570, 596, 12],⟨areaIndex (2,5,7),false,(482527/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[597, 55, 28],⟨areaIndex (2,4,8),true,(345727/1000000)⟩⟩, .regular ⟨.polynomial 79,[625, 4, 622, 5, 576],⟨areaIndex (0,1,4),true,(114423/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 39, 36, 599, 573],⟨areaIndex (0,2,7),true,(107089/500000)⟩⟩, .regular ⟨.polynomial 75,[12, 598, 37, 2, 574],⟨areaIndex (0,2,8),true,(228287/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 41, 39, 601, 575],⟨areaIndex (1,2,7),true,(103251/500000)⟩⟩, .regular ⟨.polynomial 3,[606, 42, 17, 602, 576],⟨areaIndex (2,3,7),true,(24233/200000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(24233/200000)⟩, ⟨areaIndex (1,2,7),true,(103251/500000)⟩, ⟨areaIndex (0,2,8),true,(228287/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(107089/500000)⟩, ⟨areaIndex (0,1,4),true,(114423/1000000)⟩, ⟨areaIndex (2,4,8),true,(345727/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(482527/1000000)⟩, ⟨areaIndex (1,5,9),true,(287077/500000)⟩, ⟨areaIndex (1,5,7),true,(411777/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(236507/500000)⟩, ⟨areaIndex (1,2,4),true,(470301/1000000)⟩, ⟨areaIndex (1,2,3),true,(419717/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 4,[607, 600, 605, 17, 542],⟨areaIndex (2,4,9),true,(43299/250000)⟩⟩, .regular ⟨.polynomial 67,[17, 597, 69, 606, 40],⟨areaIndex (0,3,9),true,(201299/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 598, 616, 607, 41],⟨areaIndex (1,3,9),true,(202813/1000000)⟩⟩, .regular ⟨.polynomial 47,[21, 599, 608, 601, 42],⟨areaIndex (3,5,9),true,(289173/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[18, 25, 63, 602, 31],⟨areaIndex (0,3,4),true,(25623/200000)⟩⟩, .regular ⟨.polynomial 49,[22, 601, 4, 603, 44],⟨areaIndex (4,5,9),true,(40277/125000)⟩⟩,
   .regular ⟨.polynomial 50,[46, 597, 19, 607, 12],⟨areaIndex (0,5,8),true,(39741/250000)⟩⟩, .regular ⟨.polynomial 51,[48, 598, 15, 608, 13],⟨areaIndex (1,5,8),true,(159719/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[25, 599, 609, 27, 14],⟨areaIndex (4,5,8),true,(199463/1000000)⟩⟩, .regular ⟨.polynomial 11,[610, 69, 609, 600, 15],⟨areaIndex (5,8,9),true,(16673/100000)⟩⟩,
   .regular ⟨.polynomial 52,[53, 630, 601, 25, 611, 69, 595],⟨areaIndex (2,7,8),true,(11669/100000)⟩⟩, .regular ⟨.polynomial 19,[602, 10, 600, 28, 1, 614, 56],⟨areaIndex (5,7,9),true,(34439/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(34439/200000)⟩, ⟨areaIndex (2,7,8),true,(11669/100000)⟩, ⟨areaIndex (5,8,9),true,(16673/100000)⟩,
   ⟨areaIndex (4,5,8),true,(199463/1000000)⟩, ⟨areaIndex (1,5,8),true,(159719/1000000)⟩, ⟨areaIndex (0,5,8),true,(39741/250000)⟩,
   ⟨areaIndex (4,5,9),true,(40277/125000)⟩, ⟨areaIndex (0,3,4),true,(25623/200000)⟩, ⟨areaIndex (3,5,9),true,(289173/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(202813/1000000)⟩, ⟨areaIndex (0,3,9),true,(201299/1000000)⟩, ⟨areaIndex (2,4,9),true,(43299/250000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 53,[7, 55, 33, 52, 66, 29, 554],⟨areaIndex (0,4,7),true,(5663/31250)⟩⟩, .regular ⟨.polynomial 54,[8, 614, 46, 53, 633, 31, 590],⟨areaIndex (0,3,8),true,(14371/100000)⟩⟩,
   .regular ⟨.polynomial 74,[0, 614, 40, 54, 12, 615, 556],⟨areaIndex (0,8,9),true,(214169/1000000)⟩⟩, .regular ⟨.polynomial 20,[629, 58, 36, 56, 627, 32, 557],⟨areaIndex (1,4,7),true,(43161/250000)⟩⟩,
   .regular ⟨.polynomial 55,[54, 616, 42, 57, 13, 617, 558],⟨areaIndex (1,8,9),true,(63167/250000)⟩⟩, .regular ⟨.polynomial 71,[646, 5, 629, 29, 49, 13, 596],⟨areaIndex (0,3,7),true,(111331/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[22, 8, 638, 25, 545, 12, 602],⟨areaIndex (1,4,8),true,(59409/500000)⟩⟩, .regular ⟨.polynomial 23,[22, 6, 622],⟨areaIndex (0,2,4),true,(244197/500000)⟩⟩,
   .regular ⟨.polynomial 24,[640, 13, 11],⟨areaIndex (0,4,5),true,(451427/1000000)⟩⟩, .regular ⟨.polynomial 59,[14, 56, 612],⟨areaIndex (0,5,7),true,(9509/25000)⟩⟩,
   .regular ⟨.polynomial 25,[23, 634, 22],⟨areaIndex (1,2,3),true,(420667/1000000)⟩⟩, .regular ⟨.polynomial 60,[24, 7, 626],⟨areaIndex (1,2,4),true,(236073/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(236073/500000)⟩, ⟨areaIndex (1,2,3),true,(420667/1000000)⟩, ⟨areaIndex (0,5,7),true,(9509/25000)⟩,
   ⟨areaIndex (0,4,5),true,(451427/1000000)⟩, ⟨areaIndex (0,2,4),true,(244197/500000)⟩, ⟨areaIndex (1,4,8),true,(59409/500000)⟩,
   ⟨areaIndex (0,3,7),true,(111331/1000000)⟩, ⟨areaIndex (1,8,9),true,(63167/250000)⟩, ⟨areaIndex (1,4,7),true,(43161/250000)⟩,
   ⟨areaIndex (0,8,9),true,(214169/1000000)⟩, ⟨areaIndex (0,3,8),true,(14371/100000)⟩, ⟨areaIndex (0,4,7),true,(5663/31250)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 62,[5, 16, 15],⟨areaIndex (1,4,5),true,(239/500)⟩⟩, .regular ⟨.polynomial 63,[17, 62, 616],⟨areaIndex (1,5,7),true,(206639/500000)⟩⟩,
   .regular ⟨.polynomial 72,[603, 627, 17],⟨areaIndex (2,4,8),false,(580067/1000000)⟩⟩, .regular ⟨.polynomial 28,[630, 16, 61],⟨areaIndex (2,4,8),true,(69549/200000)⟩⟩,
   .regular ⟨.polynomial 64,[629, 17, 619],⟨areaIndex (2,5,7),true,(30269/100000)⟩⟩, .regular ⟨.polynomial 76,[0, 605, 17],⟨areaIndex (2,7,9),false,(43543/100000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(420667/1000000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (0,2,5),true,(451427/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[50],⟨areaIndex (3,4,5),false,(275333/1000000)⟩⟩, .regular ⟨.polynomial 33,[50],⟨areaIndex (2,3,4),false,(52419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[619, 25, 27, 654, 66, 18, 8],⟨areaIndex (1,7,8),true,(80801/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[620, 26, 28, 655, 17, 56, 55],⟨areaIndex (3,7,8),true,(125583/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(125583/1000000)⟩, ⟨areaIndex (1,7,8),true,(80801/500000)⟩, ⟨areaIndex (2,3,4),false,(52419/200000)⟩,
   ⟨areaIndex (3,4,5),false,(275333/1000000)⟩, ⟨areaIndex (0,2,5),true,(451427/1000000)⟩, ⟨areaIndex (1,2,5),true,(420667/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(43543/100000)⟩, ⟨areaIndex (2,5,7),true,(30269/100000)⟩, ⟨areaIndex (2,4,8),true,(69549/200000)⟩,
   ⟨areaIndex (2,4,8),false,(580067/1000000)⟩, ⟨areaIndex (1,5,7),true,(206639/500000)⟩, ⟨areaIndex (1,4,5),true,(239/500)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[619, 36, 648, 37, 563, 38, 22],⟨areaIndex (0,7,8),true,(25937/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[620, 37, 649, 38, 18, 9, 70],⟨areaIndex (4,7,8),true,(138773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[617, 28, 21, 30, 652, 636, 634],⟨areaIndex (3,4,8),true,(20679/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[581, 59, 10, 39, 669, 668, 666],⟨areaIndex (0,1,7),true,(112853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[617, 59, 11, 643, 20, 8],⟨areaIndex (0,2,7),true,(43509/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[618, 60, 12, 644, 629, 20],⟨areaIndex (0,4,7),false,(107181/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[619, 61, 13, 645, 18, 11],⟨areaIndex (1,2,7),true,(208629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[620, 62, 14, 646, 625, 18],⟨areaIndex (1,4,7),false,(184027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[621, 63, 15, 647, 651, 62],⟨areaIndex (2,3,7),true,(6073/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[622, 64, 16, 648, 44, 645],⟨areaIndex (2,7,9),true,(67027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[623, 65, 17, 649, 12, 13],⟨areaIndex (3,4,7),false,(175311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[624, 66, 18, 650, 624],⟨areaIndex (4,5,7),false,(11921/25000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(11921/25000)⟩, ⟨areaIndex (3,4,7),false,(175311/1000000)⟩, ⟨areaIndex (2,7,9),true,(67027/500000)⟩,
   ⟨areaIndex (2,3,7),true,(6073/50000)⟩, ⟨areaIndex (1,4,7),false,(184027/500000)⟩, ⟨areaIndex (1,2,7),true,(208629/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(107181/250000)⟩, ⟨areaIndex (0,2,7),true,(43509/200000)⟩, ⟨areaIndex (0,1,7),true,(112853/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(20679/200000)⟩, ⟨areaIndex (4,7,8),true,(138773/1000000)⟩, ⟨areaIndex (0,7,8),true,(25937/200000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[625, 39, 649, 20, 653, 644, 44],⟨areaIndex (3,8,9),true,(10699/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[55, 640, 38, 650, 17, 27],⟨areaIndex (0,5,8),true,(80157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[56, 641, 39, 651, 19, 24],⟨areaIndex (1,5,8),true,(16073/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[57, 642, 40, 652, 627, 21],⟨areaIndex (2,8,9),false,(321669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[58, 643, 41, 653, 652, 40],⟨areaIndex (5,8,9),true,(83473/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 642, 7, 42, 660, 14, 649],⟨areaIndex (3,4,7),true,(25037/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[2, 643, 8, 43, 71, 45, 48],⟨areaIndex (4,5,7),true,(74891/250000)⟩⟩, .regular ⟨.polynomial 34,[19, 646],⟨areaIndex (2,3,5),true,(725433/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 647],⟨areaIndex (2,4,5),true,(738623/1000000)⟩⟩, .regular ⟨.polynomial 65,[16, 39, 12],⟨areaIndex (0,2,3),true,(14073/31250)⟩⟩,
   .regular ⟨.polynomial 36,[17, 45, 661],⟨areaIndex (0,2,4),true,(491761/1000000)⟩⟩, .regular ⟨.polynomial 66,[679, 9, 50],⟨areaIndex (0,4,5),true,(452777/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(452777/1000000)⟩, ⟨areaIndex (0,2,4),true,(491761/1000000)⟩, ⟨areaIndex (0,2,3),true,(14073/31250)⟩,
   ⟨areaIndex (2,4,5),true,(738623/1000000)⟩, ⟨areaIndex (2,3,5),true,(725433/1000000)⟩, ⟨areaIndex (4,5,7),true,(74891/250000)⟩,
   ⟨areaIndex (3,4,7),true,(25037/250000)⟩, ⟨areaIndex (5,8,9),true,(83473/500000)⟩, ⟨areaIndex (2,8,9),false,(321669/500000)⟩,
   ⟨areaIndex (1,5,8),true,(16073/100000)⟩, ⟨areaIndex (0,5,8),true,(80157/500000)⟩, ⟨areaIndex (3,8,9),true,(10699/62500)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 37,[10, 23, 651],⟨areaIndex (0,5,7),true,(382999/1000000)⟩⟩, .regular ⟨.polynomial 73,[11, 46, 8],⟨areaIndex (0,5,9),true,(541429/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[19, 674, 17],⟨areaIndex (1,2,3),true,(423089/1000000)⟩⟩, .regular ⟨.polynomial 39,[20, 47, 666],⟨areaIndex (1,2,4),true,(474273/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[45, 13, 55],⟨areaIndex (1,4,5),true,(479011/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 30, 656],⟨areaIndex (1,5,7),true,(103833/250000)⟩⟩,
   .regular ⟨.polynomial 78,[15, 49, 13],⟨areaIndex (1,5,9),true,(72543/125000)⟩⟩, .regular ⟨.polynomial 0,[644, 670, 12],⟨areaIndex (2,5,7),false,(239983/500000)⟩⟩,
   .regular ⟨.polynomial 43,[671, 57, 30],⟨areaIndex (2,4,8),true,(348463/1000000)⟩⟩, .regular ⟨.polynomial 79,[699, 4, 696, 5, 650],⟨areaIndex (0,1,4),true,(115633/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[11, 671, 38, 1, 647],⟨areaIndex (0,2,8),true,(232701/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 42, 40, 674, 648],⟨areaIndex (1,2,7),true,(209367/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(209367/1000000)⟩, ⟨areaIndex (0,2,8),true,(232701/1000000)⟩, ⟨areaIndex (0,1,4),true,(115633/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(348463/1000000)⟩, ⟨areaIndex (2,5,7),false,(239983/500000)⟩, ⟨areaIndex (1,5,9),true,(72543/125000)⟩,
   ⟨areaIndex (1,5,7),true,(103833/250000)⟩, ⟨areaIndex (1,4,5),true,(479011/1000000)⟩, ⟨areaIndex (1,2,4),true,(474273/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(423089/1000000)⟩, ⟨areaIndex (0,5,9),true,(541429/1000000)⟩, ⟨areaIndex (0,5,7),true,(382999/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 3,[679, 43, 16, 675, 649],⟨areaIndex (2,3,7),true,(60771/500000)⟩⟩, .regular ⟨.polynomial 4,[680, 673, 678, 16, 615],⟨areaIndex (2,4,9),true,(17327/100000)⟩⟩,
   .regular ⟨.polynomial 5,[677, 674, 0, 45, 651],⟨areaIndex (2,7,9),true,(419/3125)⟩⟩, .regular ⟨.polynomial 67,[17, 671, 70, 680, 41],⟨areaIndex (0,3,9),true,(205253/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 672, 690, 681, 42],⟨areaIndex (1,3,9),true,(51171/250000)⟩⟩, .regular ⟨.polynomial 47,[21, 673, 682, 675, 43],⟨areaIndex (3,5,9),true,(290407/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[18, 24, 65, 676, 30],⟨areaIndex (0,3,4),true,(130437/1000000)⟩⟩, .regular ⟨.polynomial 49,[22, 675, 5, 677, 45],⟨areaIndex (4,5,9),true,(323569/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[48, 671, 19, 681, 12],⟨areaIndex (0,5,8),true,(161681/1000000)⟩⟩, .regular ⟨.polynomial 51,[50, 672, 15, 682, 13],⟨areaIndex (1,5,8),true,(80993/500000)⟩⟩,
   .regular ⟨.polynomial 10,[25, 673, 683, 27, 14],⟨areaIndex (4,5,8),true,(100581/500000)⟩⟩, .regular ⟨.polynomial 11,[684, 71, 683, 674, 15],⟨areaIndex (5,8,9),true,(167837/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(167837/1000000)⟩, ⟨areaIndex (4,5,8),true,(100581/500000)⟩, ⟨areaIndex (1,5,8),true,(80993/500000)⟩,
   ⟨areaIndex (0,5,8),true,(161681/1000000)⟩, ⟨areaIndex (4,5,9),true,(323569/1000000)⟩, ⟨areaIndex (0,3,4),true,(130437/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(290407/1000000)⟩, ⟨areaIndex (1,3,9),true,(51171/250000)⟩, ⟨areaIndex (0,3,9),true,(205253/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(419/3125)⟩, ⟨areaIndex (2,4,9),true,(17327/100000)⟩, ⟨areaIndex (2,3,7),true,(60771/500000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 52,[55, 704, 675, 25, 685, 71, 669],⟨areaIndex (2,7,8),true,(29587/250000)⟩⟩, .regular ⟨.polynomial 19,[676, 11, 674, 28, 1, 688, 58],⟨areaIndex (5,7,9),true,(173109/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 687, 47, 54, 706, 30, 663],⟨areaIndex (0,3,8),true,(72359/500000)⟩⟩, .regular ⟨.polynomial 74,[0, 687, 38, 55, 11, 688, 629],⟨areaIndex (0,8,9),true,(108489/500000)⟩⟩,
   .regular ⟨.polynomial 20,[702, 59, 34, 57, 700, 31, 630],⟨areaIndex (1,4,7),true,(173497/1000000)⟩⟩, .regular ⟨.polynomial 71,[718, 3, 701, 27, 49, 11, 668],⟨areaIndex (0,3,7),true,(112391/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[20, 6, 710, 23, 617, 10, 674],⟨areaIndex (1,4,8),true,(120001/1000000)⟩⟩, .regular ⟨.polynomial 82,[1, 49, 44],⟨areaIndex (0,3,4),false,(122911/250000)⟩⟩,
   .regular ⟨.polynomial 24,[712, 11, 9],⟨areaIndex (0,4,5),true,(455843/1000000)⟩⟩, .regular ⟨.polynomial 59,[12, 56, 684],⟨areaIndex (0,5,7),true,(192183/500000)⟩⟩,
   .regular ⟨.polynomial 83,[13, 6, 10],⟨areaIndex (0,5,9),true,(8539/15625)⟩⟩, .regular ⟨.polynomial 25,[23, 707, 22],⟨areaIndex (1,2,3),true,(423909/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(423909/1000000)⟩, ⟨areaIndex (0,5,9),true,(8539/15625)⟩, ⟨areaIndex (0,5,7),true,(192183/500000)⟩,
   ⟨areaIndex (0,4,5),true,(455843/1000000)⟩, ⟨areaIndex (0,3,4),false,(122911/250000)⟩, ⟨areaIndex (1,4,8),true,(120001/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(112391/1000000)⟩, ⟨areaIndex (1,4,7),true,(173497/1000000)⟩, ⟨areaIndex (0,8,9),true,(108489/500000)⟩,
   ⟨areaIndex (0,3,8),true,(72359/500000)⟩, ⟨areaIndex (5,7,9),true,(173109/1000000)⟩, ⟨areaIndex (2,7,8),true,(29587/250000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 60,[24, 7, 699],⟨areaIndex (1,2,4),true,(59483/125000)⟩⟩, .regular ⟨.polynomial 84,[66, 676, 697],⟨areaIndex (1,2,9),true,(70091/500000)⟩⟩,
   .regular ⟨.polynomial 85,[710, 54, 51],⟨areaIndex (1,3,4),false,(90073/200000)⟩⟩, .regular ⟨.polynomial 63,[17, 64, 690],⟨areaIndex (1,5,7),true,(104147/250000)⟩⟩,
   .regular ⟨.polynomial 26,[27, 15, 64],⟨areaIndex (2,3,8),true,(365473/1000000)⟩⟩, .regular ⟨.polynomial 28,[704, 16, 63],⟨areaIndex (2,4,8),true,(350121/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[703, 17, 693],⟨areaIndex (2,5,7),true,(76087/250000)⟩⟩, .regular ⟨.polynomial 29,[18, 28, 692],⟨areaIndex (2,8,9),true,(86357/250000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 52, 693],⟨areaIndex (2,7,9),false,(43199/100000)⟩⟩, .regular ⟨.polynomial 30,[9],⟨areaIndex (1,2,5),true,(423909/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[13],⟨areaIndex (0,2,5),true,(455843/1000000)⟩⟩, .regular ⟨.polynomial 32,[51],⟨areaIndex (3,4,5),false,(274567/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(274567/1000000)⟩, ⟨areaIndex (0,2,5),true,(455843/1000000)⟩, ⟨areaIndex (1,2,5),true,(423909/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(43199/100000)⟩, ⟨areaIndex (2,8,9),true,(86357/250000)⟩, ⟨areaIndex (2,5,7),true,(76087/250000)⟩,
   ⟨areaIndex (2,4,8),true,(350121/1000000)⟩, ⟨areaIndex (2,3,8),true,(365473/1000000)⟩, ⟨areaIndex (1,5,7),true,(104147/250000)⟩,
   ⟨areaIndex (1,3,4),false,(90073/200000)⟩, ⟨areaIndex (1,2,9),true,(70091/500000)⟩, ⟨areaIndex (1,2,4),true,(59483/125000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 33,[51],⟨areaIndex (2,3,4),false,(261377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[692, 36, 721, 37, 636, 38, 22],⟨areaIndex (0,7,8),true,(26153/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[693, 37, 722, 38, 19, 8, 71],⟨areaIndex (4,7,8),true,(27873/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[688, 56, 8, 714, 14, 5],⟨areaIndex (1,2,7),true,(211169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[689, 57, 9, 715, 38, 712],⟨areaIndex (2,7,9),true,(134409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[690, 58, 10, 716, 4, 5],⟨areaIndex (3,4,7),false,(174267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[691, 59, 11, 717, 719, 710, 36],⟨areaIndex (3,7,9),true,(2851/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[692, 32, 716, 13, 18, 9],⟨areaIndex (1,2,8),true,(220823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[693, 33, 717, 14, 721, 712, 38],⟨areaIndex (3,8,9),true,(172213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[49, 708, 32, 718, 10, 23],⟨areaIndex (0,5,8),true,(81401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[50, 709, 33, 719, 12, 18],⟨areaIndex (1,5,8),true,(162857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[51, 710, 34, 720, 695, 14],⟨areaIndex (2,8,9),false,(641247/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(641247/1000000)⟩, ⟨areaIndex (1,5,8),true,(162857/1000000)⟩, ⟨areaIndex (0,5,8),true,(81401/500000)⟩,
   ⟨areaIndex (3,8,9),true,(172213/1000000)⟩, ⟨areaIndex (1,2,8),true,(220823/1000000)⟩, ⟨areaIndex (3,7,9),true,(2851/25000)⟩,
   ⟨areaIndex (3,4,7),false,(174267/1000000)⟩, ⟨areaIndex (2,7,9),true,(134409/1000000)⟩, ⟨areaIndex (1,2,7),true,(211169/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(27873/200000)⟩, ⟨areaIndex (0,7,8),true,(26153/200000)⟩, ⟨areaIndex (2,3,4),false,(261377/1000000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[0, 709, 7, 35, 63, 37, 40],⟨areaIndex (4,5,7),true,(301701/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(301701/1000000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(455843/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(122911/250000)⟩, ⟨areaIndex (0,3,8),true,(72359/500000)⟩, ⟨areaIndex (0,3,9),true,(205253/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(455843/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(192183/500000)⟩,
   ⟨areaIndex (0,5,8),true,(81401/500000)⟩, ⟨areaIndex (0,5,9),true,(8539/15625)⟩, ⟨areaIndex (0,7,8),true,(26153/200000)⟩,
   ⟨areaIndex (1,2,3),true,(423909/1000000)⟩, ⟨areaIndex (1,2,4),true,(59483/125000)⟩, ⟨areaIndex (1,2,7),true,(211169/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(220823/1000000)⟩, ⟨areaIndex (1,2,9),true,(70091/500000)⟩, ⟨areaIndex (1,3,4),false,(90073/200000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(51171/250000)⟩, ⟨areaIndex (1,5,8),true,(162857/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(261377/1000000)⟩, ⟨areaIndex (2,3,8),true,(365473/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(738623/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(76087/250000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,7,8),true,(29587/250000)⟩,
   ⟨areaIndex (2,8,9),true,(86357/250000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(174267/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(290407/1000000)⟩, ⟨areaIndex (3,7,9),true,(2851/25000)⟩,
   ⟨areaIndex (3,8,9),true,(172213/1000000)⟩, ⟨areaIndex (4,5,7),true,(301701/1000000)⟩, ⟨areaIndex (4,5,8),true,(100581/500000)⟩,
   ⟨areaIndex (4,7,8),true,(27873/200000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hsub : exported.all (state58.contains) = true := by decide +kernel
  intro e he
  exact hb59 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmppmpStage0
