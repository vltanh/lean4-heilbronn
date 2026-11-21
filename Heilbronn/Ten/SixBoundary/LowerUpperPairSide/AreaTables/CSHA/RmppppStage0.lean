module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmppppStage0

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,5),false,(87253/100000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,8,9),false,(15290685683/20000000000)⟩, ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩, ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩,
   ⟨areaIndex (0,5,9),false,(878701/1000000)⟩, ⟨areaIndex (0,4,5),false,(76669298353/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(87253/100000)⟩, ⟨areaIndex (0,2,3),false,(87964404571/100000000000)⟩, ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(12747/100000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(153758589/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(12035595429/100000000000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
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
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (15290685683/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495078719/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (87253/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (87964404571/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (818980441199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (153758589/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (12035595429/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation6 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 1 2 3 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 3 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 5 7 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 5 1 3 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 7 0 1 3 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 2 4 5 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,1,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,5,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,7,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,1,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,8,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 3 0 2 5 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 7 2 3 5 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 5 0 3 4 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 8 2 3 5 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,2,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,5,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (0,2,4) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,5,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,3,5) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 0 4 2 5 7 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,3,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,5,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,5,7) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 5 0 4 7 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (2,4,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,5,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (2,5,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,4,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨4,0,3,5,7⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (0,2,3) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 2 5 0 3 4 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 5 0 3 8 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,5,8,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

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
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 28, 17],⟨areaIndex (2,5,7),false,(68653/100000)⟩⟩, .regular ⟨.polynomial 1,[2, 27, 17],⟨areaIndex (2,4,8),false,(68653/100000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 27, 53, 43, 10],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 3,[35, 30, 34, 31, 4],⟨areaIndex (2,3,7),true,(11473/100000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 29, 34, 33, 6],⟨areaIndex (2,4,9),true,(158489/1000000)⟩⟩, .regular ⟨.polynomial 5,[33, 30, 0, 32, 6],⟨areaIndex (2,7,9),true,(124649/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 44, 54, 45, 17],⟨areaIndex (3,5,7),true,(110489/1000000)⟩⟩, .regular ⟨.polynomial 7,[36, 22, 35, 23, 5],⟨areaIndex (4,5,7),true,(10661/100000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 27, 33, 31, 10],⟨areaIndex (4,5,9),true,(133709/1000000)⟩⟩, .regular ⟨.polynomial 9,[40, 23, 35, 2, 8],⟨areaIndex (3,5,8),true,(108979/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 24, 36, 2, 9],⟨areaIndex (4,5,8),true,(108453/1000000)⟩⟩, .regular ⟨.polynomial 11,[37, 24, 36, 25, 10],⟨areaIndex (5,8,9),true,(10661/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(10661/100000)⟩, ⟨areaIndex (4,5,8),true,(108453/1000000)⟩, ⟨areaIndex (3,5,8),true,(108979/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(133709/1000000)⟩, ⟨areaIndex (4,5,7),true,(10661/100000)⟩, ⟨areaIndex (3,5,7),true,(110489/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(124649/1000000)⟩, ⟨areaIndex (2,4,9),true,(158489/1000000)⟩, ⟨areaIndex (2,3,7),true,(11473/100000)⟩,
   ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (2,4,8),false,(68653/100000)⟩, ⟨areaIndex (2,5,7),false,(68653/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 66, 39, 65, 8, 64, 14],⟨areaIndex (0,1,7),true,(51163/500000)⟩⟩, .regular ⟨.polynomial 13,[62, 41, 59, 45, 61, 42, 22],⟨areaIndex (3,5,7),true,(36117/250000)⟩⟩,
   .regular ⟨.polynomial 14,[28, 9, 26, 43, 2, 42, 12],⟨areaIndex (5,7,9),true,(129923/1000000)⟩⟩, .regular ⟨.polynomial 15,[53, 40, 33, 12, 52, 42, 17],⟨areaIndex (1,7,9),true,(103891/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[69, 43, 65, 58, 68, 12, 21],⟨areaIndex (0,2,7),true,(23119/200000)⟩⟩, .regular ⟨.polynomial 17,[46, 29, 8, 41, 12, 31, 17],⟨areaIndex (4,7,8),true,(6297/62500)⟩⟩,
   .regular ⟨.polynomial 18,[5, 66, 56],⟨areaIndex (0,1,3),true,(144163/500000)⟩⟩, .regular ⟨.polynomial 19,[66, 64, 8],⟨areaIndex (0,4,5),true,(294453/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[24, 4, 5],⟨areaIndex (1,5,7),false,(740671/1000000)⟩⟩, .regular ⟨.polynomial 21,[49, 45, 3],⟨areaIndex (2,4,8),true,(8961/31250)⟩⟩,
   .regular ⟨.polynomial 22,[46, 16, 34],⟨areaIndex (2,8,9),true,(310649/1000000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (0,2,5),true,(294453/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(294453/1000000)⟩, ⟨areaIndex (2,8,9),true,(310649/1000000)⟩, ⟨areaIndex (2,4,8),true,(8961/31250)⟩,
   ⟨areaIndex (1,5,7),false,(740671/1000000)⟩, ⟨areaIndex (0,4,5),true,(294453/1000000)⟩, ⟨areaIndex (0,1,3),true,(144163/500000)⟩,
   ⟨areaIndex (4,7,8),true,(6297/62500)⟩, ⟨areaIndex (0,2,7),true,(23119/200000)⟩, ⟨areaIndex (1,7,9),true,(103891/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(129923/1000000)⟩, ⟨areaIndex (3,5,7),true,(36117/250000)⟩, ⟨areaIndex (0,1,7),true,(51163/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 25,[54],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[36, 22, 74, 9, 6, 55, 49],⟨areaIndex (4,5,7),true,(36563/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[37, 23, 75, 10, 74, 5, 48],⟨areaIndex (4,7,8),true,(28371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[35, 17, 73, 75, 76, 50, 14],⟨areaIndex (3,7,8),true,(99243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[34, 15, 65, 67, 70, 59, 54],⟨areaIndex (2,7,9),true,(18681/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[9, 44, 63, 65, 70, 53, 52],⟨areaIndex (3,4,8),true,(25157/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[34, 43, 15, 64, 71, 0, 51],⟨areaIndex (3,4,7),true,(101427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[35, 44, 16, 65, 71, 22, 51],⟨areaIndex (3,5,7),true,(84139/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 0, 60, 29, 87, 14, 85],⟨areaIndex (0,1,7),true,(153083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[35, 7, 61, 62, 35],⟨areaIndex (2,5,7),false,(119343/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[0, 49, 59, 61, 66, 2],⟨areaIndex (3,5,8),true,(33597/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(33597/250000)⟩, ⟨areaIndex (2,5,7),false,(119343/200000)⟩, ⟨areaIndex (0,1,7),true,(153083/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(84139/500000)⟩, ⟨areaIndex (3,4,7),true,(101427/1000000)⟩, ⟨areaIndex (3,4,8),true,(25157/250000)⟩,
   ⟨areaIndex (2,7,9),true,(18681/125000)⟩, ⟨areaIndex (3,7,8),true,(99243/1000000)⟩, ⟨areaIndex (4,7,8),true,(28371/250000)⟩,
   ⟨areaIndex (4,5,7),true,(36563/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[1, 50, 60, 62, 65, 9],⟨areaIndex (4,5,8),true,(68327/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 51, 61, 63, 62, 22],⟨areaIndex (5,8,9),true,(128411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[38, 0, 15, 64, 79, 42],⟨areaIndex (1,8,9),false,(181087/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[39, 1, 16, 65, 39],⟨areaIndex (2,8,9),false,(86113/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 52, 10, 64, 71, 4, 59],⟨areaIndex (3,5,7),true,(183111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[1, 53, 11, 65, 70, 4, 32],⟨areaIndex (4,5,7),true,(41997/200000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 56],⟨areaIndex (1,3,5),true,(699093/1000000)⟩⟩, .regular ⟨.polynomial 27,[14, 57],⟨areaIndex (2,3,5),true,(699093/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 58],⟨areaIndex (2,4,5),true,(356667/500000)⟩⟩, .regular ⟨.polynomial 29,[11, 93, 83],⟨areaIndex (0,1,3),true,(339083/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[47, 74, 4],⟨areaIndex (2,5,7),false,(113909/200000)⟩⟩, .regular ⟨.polynomial 1,[48, 73, 10],⟨areaIndex (2,4,8),false,(160719/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(160719/250000)⟩, ⟨areaIndex (2,5,7),false,(113909/200000)⟩, ⟨areaIndex (0,1,3),true,(339083/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(356667/500000)⟩, ⟨areaIndex (2,3,5),true,(699093/1000000)⟩, ⟨areaIndex (1,3,5),true,(699093/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(41997/200000)⟩, ⟨areaIndex (3,5,7),true,(183111/1000000)⟩, ⟨areaIndex (2,8,9),false,(86113/125000)⟩,
   ⟨areaIndex (1,8,9),false,(181087/250000)⟩, ⟨areaIndex (5,8,9),true,(128411/1000000)⟩, ⟨areaIndex (4,5,8),true,(68327/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[72, 18, 60],⟨areaIndex (2,8,9),true,(41931/125000)⟩⟩, .regular ⟨.polynomial 3,[81, 76, 5, 77, 50],⟨areaIndex (2,3,7),true,(115273/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[82, 75, 80, 5, 25],⟨areaIndex (2,4,9),true,(170677/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 71, 81, 74, 25],⟨areaIndex (3,5,9),true,(120367/500000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 72, 1, 75, 26],⟨areaIndex (4,5,9),true,(26867/100000)⟩⟩, .regular ⟨.polynomial 33,[29, 67, 99, 79, 6],⟨areaIndex (0,5,8),true,(46819/500000)⟩⟩,
   .regular ⟨.polynomial 9,[10, 68, 80, 13, 7],⟨areaIndex (3,5,8),true,(144053/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 69, 81, 13, 8],⟨areaIndex (4,5,8),true,(150767/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[82, 41, 81, 70, 9],⟨areaIndex (5,8,9),true,(16817/125000)⟩⟩, .regular ⟨.polynomial 34,[33, 95, 84, 11, 103, 100, 62],⟨areaIndex (0,2,7),true,(29881/200000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 100, 83, 96, 88, 94, 33],⟨areaIndex (1,7,9),true,(124451/1000000)⟩⟩, .regular ⟨.polynomial 14,[73, 8, 71, 14, 2, 87, 11],⟨areaIndex (5,7,9),true,(29469/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(29469/200000)⟩, ⟨areaIndex (1,7,9),true,(124451/1000000)⟩, ⟨areaIndex (0,2,7),true,(29881/200000)⟩,
   ⟨areaIndex (5,8,9),true,(16817/125000)⟩, ⟨areaIndex (4,5,8),true,(150767/1000000)⟩, ⟨areaIndex (3,5,8),true,(144053/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(46819/500000)⟩, ⟨areaIndex (4,5,9),true,(26867/100000)⟩, ⟨areaIndex (3,5,9),true,(120367/500000)⟩,
   ⟨areaIndex (2,4,9),true,(170677/1000000)⟩, ⟨areaIndex (2,3,7),true,(115273/1000000)⟩, ⟨areaIndex (2,8,9),true,(41931/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[110, 87, 28, 36, 108, 15, 35],⟨areaIndex (0,4,7),true,(35773/250000)⟩⟩, .regular ⟨.polynomial 37,[17, 73, 9, 85, 91, 75, 61],⟨areaIndex (3,7,8),true,(26379/250000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 74, 9, 86, 11, 76, 62],⟨areaIndex (4,7,8),true,(368/3125)⟩⟩, .regular ⟨.polynomial 38,[5, 2, 91],⟨areaIndex (0,2,4),true,(385497/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[111, 10, 8],⟨areaIndex (0,4,5),true,(67481/200000)⟩⟩, .regular ⟨.polynomial 39,[11, 109, 79],⟨areaIndex (0,5,7),true,(139819/500000)⟩⟩,
   .regular ⟨.polynomial 20,[70, 7, 6],⟨areaIndex (1,5,7),false,(702689/1000000)⟩⟩, .regular ⟨.polynomial 23,[2],⟨areaIndex (0,2,5),true,(67481/200000)⟩⟩,
   .regular ⟨.polynomial 25,[23],⟨areaIndex (2,3,4),false,(143333/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 83, 102, 104, 109, 92, 37],⟨areaIndex (3,4,8),true,(25539/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[31, 82, 11, 103, 110, 0, 90],⟨areaIndex (3,4,7),true,(102373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[32, 83, 12, 104, 28, 16, 19],⟨areaIndex (3,5,7),true,(14233/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(14233/62500)⟩, ⟨areaIndex (3,4,7),true,(102373/1000000)⟩, ⟨areaIndex (3,4,8),true,(25539/250000)⟩,
   ⟨areaIndex (2,3,4),false,(143333/500000)⟩, ⟨areaIndex (0,2,5),true,(67481/200000)⟩, ⟨areaIndex (1,5,7),false,(702689/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(139819/500000)⟩, ⟨areaIndex (0,4,5),true,(67481/200000)⟩, ⟨areaIndex (0,2,4),true,(385497/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(368/3125)⟩, ⟨areaIndex (3,7,8),true,(26379/250000)⟩, ⟨areaIndex (0,4,7),true,(35773/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[47, 0, 99, 22, 47],⟨areaIndex (2,5,7),false,(563999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[74, 31, 100, 101, 9, 5],⟨areaIndex (0,2,7),true,(159229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 88, 98, 100, 6, 8],⟨areaIndex (0,5,8),true,(50873/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 89, 99, 101, 31, 3],⟨areaIndex (3,5,8),true,(152827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[3, 90, 100, 102, 31, 34],⟨areaIndex (4,5,8),true,(152249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 91, 101, 103, 102, 17],⟨areaIndex (5,8,9),true,(34683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[78, 0, 29, 104, 119, 82],⟨areaIndex (1,8,9),false,(142449/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[79, 1, 30, 105, 79],⟨areaIndex (2,8,9),false,(678583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 92, 50, 104, 36, 4, 28],⟨areaIndex (3,5,7),true,(11987/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[1, 93, 51, 105, 36, 4, 28],⟨areaIndex (4,5,7),true,(245101/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 96],⟨areaIndex (1,3,5),true,(352683/500000)⟩⟩, .regular ⟨.polynomial 27,[21, 97],⟨areaIndex (2,3,5),true,(352683/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(352683/500000)⟩, ⟨areaIndex (1,3,5),true,(352683/500000)⟩, ⟨areaIndex (4,5,7),true,(245101/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(11987/50000)⟩, ⟨areaIndex (2,8,9),false,(678583/1000000)⟩, ⟨areaIndex (1,8,9),false,(142449/200000)⟩,
   ⟨areaIndex (5,8,9),true,(34683/250000)⟩, ⟨areaIndex (4,5,8),true,(152249/1000000)⟩, ⟨areaIndex (3,5,8),true,(152827/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(50873/500000)⟩, ⟨areaIndex (0,2,7),true,(159229/1000000)⟩, ⟨areaIndex (2,5,7),false,(563999/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[21, 98],⟨areaIndex (2,4,5),true,(71761/100000)⟩⟩, .regular ⟨.polynomial 40,[11, 24, 113],⟨areaIndex (0,2,4),true,(395321/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 130, 100],⟨areaIndex (0,5,7),true,(143873/500000)⟩⟩, .regular ⟨.polynomial 42,[92, 125, 6],⟨areaIndex (1,5,7),false,(328709/500000)⟩⟩,
   .regular ⟨.polynomial 0,[89, 116, 6],⟨areaIndex (2,5,7),false,(534429/1000000)⟩⟩, .regular ⟨.polynomial 1,[90, 115, 12],⟨areaIndex (2,4,8),false,(627281/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[144, 115, 22, 131, 98],⟨areaIndex (1,2,5),true,(69107/500000)⟩⟩, .regular ⟨.polynomial 43,[5, 118, 23, 119, 92],⟨areaIndex (0,2,7),true,(16237/100000)⟩⟩,
   .regular ⟨.polynomial 3,[124, 119, 8, 120, 93],⟨areaIndex (2,3,7),true,(57971/500000)⟩⟩, .regular ⟨.polynomial 4,[125, 118, 123, 8, 68],⟨areaIndex (2,4,9),true,(34223/200000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 114, 124, 117, 25],⟨areaIndex (3,5,9),true,(51801/200000)⟩⟩, .regular ⟨.polynomial 32,[10, 115, 1, 118, 26],⟨areaIndex (4,5,9),true,(288319/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(288319/1000000)⟩, ⟨areaIndex (3,5,9),true,(51801/200000)⟩, ⟨areaIndex (2,4,9),true,(34223/200000)⟩,
   ⟨areaIndex (2,3,7),true,(57971/500000)⟩, ⟨areaIndex (0,2,7),true,(16237/100000)⟩, ⟨areaIndex (1,2,5),true,(69107/500000)⟩,
   ⟨areaIndex (2,4,8),false,(627281/1000000)⟩, ⟨areaIndex (2,5,7),false,(534429/1000000)⟩, ⟨areaIndex (1,5,7),false,(328709/500000)⟩,
   ⟨areaIndex (0,5,7),true,(143873/500000)⟩, ⟨areaIndex (0,2,4),true,(395321/1000000)⟩, ⟨areaIndex (2,4,5),true,(71761/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[28, 110, 9, 122, 7],⟨areaIndex (0,5,8),true,(108787/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 21, 14, 123, 72],⟨areaIndex (1,5,8),true,(95613/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 112, 124, 17, 9],⟨areaIndex (3,5,8),true,(10279/62500)⟩⟩, .regular ⟨.polynomial 10,[14, 113, 125, 17, 10],⟨areaIndex (4,5,8),true,(20941/125000)⟩⟩,
   .regular ⟨.polynomial 11,[126, 40, 125, 114, 11],⟨areaIndex (5,8,9),true,(18301/125000)⟩⟩, .regular ⟨.polynomial 45,[128, 148, 115, 15, 127, 40, 108],⟨areaIndex (2,7,8),true,(6197/62500)⟩⟩,
   .regular ⟨.polynomial 35,[7, 144, 127, 140, 132, 138, 77],⟨areaIndex (1,7,9),true,(31581/250000)⟩⟩, .regular ⟨.polynomial 14,[117, 9, 115, 18, 2, 131, 13],⟨areaIndex (5,7,9),true,(153467/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[154, 131, 33, 36, 152, 19, 79],⟨areaIndex (0,4,7),true,(74343/500000)⟩⟩, .regular ⟨.polynomial 37,[21, 117, 10, 3, 135, 119, 105],⟨areaIndex (3,7,8),true,(54887/500000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 118, 10, 4, 12, 120, 106],⟨areaIndex (4,7,8),true,(61099/500000)⟩⟩, .regular ⟨.polynomial 38,[15, 2, 135],⟨areaIndex (0,2,4),true,(50507/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(50507/125000)⟩, ⟨areaIndex (4,7,8),true,(61099/500000)⟩, ⟨areaIndex (3,7,8),true,(54887/500000)⟩,
   ⟨areaIndex (0,4,7),true,(74343/500000)⟩, ⟨areaIndex (5,7,9),true,(153467/1000000)⟩, ⟨areaIndex (1,7,9),true,(31581/250000)⟩,
   ⟨areaIndex (2,7,8),true,(6197/62500)⟩, ⟨areaIndex (5,8,9),true,(18301/125000)⟩, ⟨areaIndex (4,5,8),true,(20941/125000)⟩,
   ⟨areaIndex (3,5,8),true,(10279/62500)⟩, ⟨areaIndex (1,5,8),true,(95613/1000000)⟩, ⟨areaIndex (0,5,8),true,(108787/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 19,[155, 11, 8],⟨areaIndex (0,4,5),true,(73863/200000)⟩⟩, .regular ⟨.polynomial 39,[12, 153, 123],⟨areaIndex (0,5,7),true,(294787/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 8, 4],⟨areaIndex (2,3,8),true,(81217/250000)⟩⟩, .regular ⟨.polynomial 47,[137, 9, 125],⟨areaIndex (2,5,7),true,(8911/31250)⟩⟩,
   .regular ⟨.polynomial 22,[10, 82, 124],⟨areaIndex (2,8,9),true,(427/1250)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(73863/200000)⟩⟩,
   .regular ⟨.polynomial 25,[29],⟨areaIndex (2,3,4),false,(28239/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[122, 15, 18, 162, 163, 44, 34],⟨areaIndex (3,7,8),true,(112129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[28, 130, 149, 18, 156, 139, 45],⟨areaIndex (3,4,8),true,(51479/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[38, 129, 14, 150, 157, 0, 137],⟨areaIndex (3,4,7),true,(102699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[39, 130, 15, 151, 35, 19, 23],⟨areaIndex (3,5,7),true,(49487/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[94, 20, 145, 8, 28, 36],⟨areaIndex (1,5,8),true,(97387/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(97387/1000000)⟩, ⟨areaIndex (3,5,7),true,(49487/200000)⟩, ⟨areaIndex (3,4,7),true,(102699/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(51479/500000)⟩, ⟨areaIndex (3,7,8),true,(112129/1000000)⟩, ⟨areaIndex (2,3,4),false,(28239/100000)⟩,
   ⟨areaIndex (0,2,5),true,(73863/200000)⟩, ⟨areaIndex (2,8,9),true,(427/1250)⟩, ⟨areaIndex (2,5,7),true,(8911/31250)⟩,
   ⟨areaIndex (2,3,8),true,(81217/250000)⟩, ⟨areaIndex (0,5,7),true,(294787/1000000)⟩, ⟨areaIndex (0,4,5),true,(73863/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[95, 21, 146, 9, 152, 121],⟨areaIndex (2,4,8),false,(611781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[122, 39, 9, 149, 13, 7],⟨areaIndex (0,2,7),true,(171413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[33, 136, 20, 148, 8, 12],⟨areaIndex (0,5,8),true,(23113/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[34, 137, 21, 149, 39, 4],⟨areaIndex (3,5,8),true,(41451/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[35, 138, 22, 150, 149, 20],⟨areaIndex (5,8,9),true,(73737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[125, 0, 12, 151, 166, 129],⟨areaIndex (1,8,9),false,(701993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[126, 1, 13, 152, 126],⟨areaIndex (2,8,9),false,(669841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 139, 97, 25, 43, 3, 32],⟨areaIndex (3,5,7),true,(15907/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[1, 140, 98, 26, 43, 28, 32],⟨areaIndex (4,5,7),true,(13089/50000)⟩⟩, .regular ⟨.polynomial 26,[13, 143],⟨areaIndex (1,3,5),true,(711979/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 144],⟨areaIndex (2,3,5),true,(711979/1000000)⟩⟩, .regular ⟨.polynomial 28,[24, 145],⟨areaIndex (2,4,5),true,(11282/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(11282/15625)⟩, ⟨areaIndex (2,3,5),true,(711979/1000000)⟩, ⟨areaIndex (1,3,5),true,(711979/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(13089/50000)⟩, ⟨areaIndex (3,5,7),true,(15907/62500)⟩, ⟨areaIndex (2,8,9),false,(669841/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(701993/1000000)⟩, ⟨areaIndex (5,8,9),true,(73737/500000)⟩, ⟨areaIndex (3,5,8),true,(41451/250000)⟩,
   ⟨areaIndex (0,5,8),true,(23113/200000)⟩, ⟨areaIndex (0,2,7),true,(171413/1000000)⟩, ⟨areaIndex (2,4,8),false,(611781/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[10, 27, 160],⟨areaIndex (0,2,4),true,(413099/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 177, 147],⟨areaIndex (0,5,7),true,(60313/200000)⟩⟩,
   .regular ⟨.polynomial 42,[139, 172, 6],⟨areaIndex (1,5,7),false,(321323/500000)⟩⟩, .regular ⟨.polynomial 48,[15, 168, 149],⟨areaIndex (1,5,7),true,(283387/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[137, 164, 7],⟨areaIndex (2,5,7),false,(2071/4000)⟩⟩, .regular ⟨.polynomial 2,[191, 162, 23, 178, 145],⟨areaIndex (1,2,5),true,(14249/100000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 26, 24, 166, 139],⟨areaIndex (0,2,7),true,(174369/1000000)⟩⟩, .regular ⟨.polynomial 3,[171, 27, 8, 167, 140],⟨areaIndex (2,3,7),true,(23509/200000)⟩⟩,
   .regular ⟨.polynomial 4,[172, 165, 170, 8, 115],⟨areaIndex (2,4,9),true,(17157/100000)⟩⟩, .regular ⟨.polynomial 31,[10, 161, 171, 164, 26],⟨areaIndex (3,5,9),true,(53021/200000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 162, 1, 165, 27],⟨areaIndex (4,5,9),true,(36787/125000)⟩⟩, .regular ⟨.polynomial 33,[29, 157, 9, 169, 6],⟨areaIndex (0,5,8),true,(24101/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(24101/200000)⟩, ⟨areaIndex (4,5,9),true,(36787/125000)⟩, ⟨areaIndex (3,5,9),true,(53021/200000)⟩,
   ⟨areaIndex (2,4,9),true,(17157/100000)⟩, ⟨areaIndex (2,3,7),true,(23509/200000)⟩, ⟨areaIndex (0,2,7),true,(174369/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(14249/100000)⟩, ⟨areaIndex (2,5,7),false,(2071/4000)⟩, ⟨areaIndex (1,5,7),true,(283387/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(321323/500000)⟩, ⟨areaIndex (0,5,7),true,(60313/200000)⟩, ⟨areaIndex (0,2,4),true,(413099/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 44,[6, 20, 14, 170, 119],⟨areaIndex (1,5,8),true,(99051/1000000)⟩⟩, .regular ⟨.polynomial 9,[14, 159, 171, 17, 8],⟨areaIndex (3,5,8),true,(43401/250000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 160, 172, 17, 9],⟨areaIndex (4,5,8),true,(88359/500000)⟩⟩, .regular ⟨.polynomial 11,[173, 43, 172, 161, 10],⟨areaIndex (5,8,9),true,(4757/31250)⟩⟩,
   .regular ⟨.polynomial 45,[36, 195, 162, 15, 174, 43, 155],⟨areaIndex (2,7,8),true,(102733/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 191, 174, 187, 179, 13, 124],⟨areaIndex (1,7,9),true,(127399/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[164, 9, 162, 18, 2, 178, 29],⟨areaIndex (5,7,9),true,(158983/1000000)⟩⟩, .regular ⟨.polynomial 36,[201, 39, 33, 37, 199, 19, 126],⟨areaIndex (0,4,7),true,(153691/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 178, 45, 38, 199, 40, 153],⟨areaIndex (0,7,8),true,(98497/1000000)⟩⟩, .regular ⟨.polynomial 37,[22, 165, 11, 4, 183, 167, 153],⟨areaIndex (3,7,8),true,(28039/250000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 166, 11, 5, 13, 168, 154],⟨areaIndex (4,7,8),true,(62253/500000)⟩⟩, .regular ⟨.polynomial 38,[16, 3, 183],⟨areaIndex (0,2,4),true,(21053/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(21053/50000)⟩, ⟨areaIndex (4,7,8),true,(62253/500000)⟩, ⟨areaIndex (3,7,8),true,(28039/250000)⟩,
   ⟨areaIndex (0,7,8),true,(98497/1000000)⟩, ⟨areaIndex (0,4,7),true,(153691/1000000)⟩, ⟨areaIndex (5,7,9),true,(158983/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(127399/1000000)⟩, ⟨areaIndex (2,7,8),true,(102733/1000000)⟩, ⟨areaIndex (5,8,9),true,(4757/31250)⟩,
   ⟨areaIndex (4,5,8),true,(88359/500000)⟩, ⟨areaIndex (3,5,8),true,(43401/250000)⟩, ⟨areaIndex (1,5,8),true,(99051/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 19,[203, 12, 9],⟨areaIndex (0,4,5),true,(390223/1000000)⟩⟩, .regular ⟨.polynomial 39,[13, 4, 171],⟨areaIndex (0,5,7),true,(156001/500000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 9, 4],⟨areaIndex (2,3,8),true,(166217/500000)⟩⟩, .regular ⟨.polynomial 50,[160, 185, 12],⟨areaIndex (2,4,8),false,(150703/250000)⟩⟩,
   .regular ⟨.polynomial 47,[186, 11, 174],⟨areaIndex (2,5,7),true,(288733/1000000)⟩⟩, .regular ⟨.polynomial 22,[12, 131, 173],⟨areaIndex (2,8,9),true,(345181/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (0,2,5),true,(390223/1000000)⟩⟩, .regular ⟨.polynomial 25,[31],⟨areaIndex (2,3,4),false,(4343/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[171, 17, 20, 211, 212, 46, 36],⟨areaIndex (3,7,8),true,(22823/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[30, 179, 198, 20, 205, 188, 47],⟨areaIndex (3,4,8),true,(103287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[40, 178, 16, 199, 206, 0, 186],⟨areaIndex (3,4,7),true,(25729/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[41, 179, 17, 200, 37, 21, 25],⟨areaIndex (3,5,7),true,(257049/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(257049/1000000)⟩, ⟨areaIndex (3,4,7),true,(25729/250000)⟩, ⟨areaIndex (3,4,8),true,(103287/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(22823/200000)⟩, ⟨areaIndex (2,3,4),false,(4343/15625)⟩, ⟨areaIndex (0,2,5),true,(390223/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(345181/1000000)⟩, ⟨areaIndex (2,5,7),true,(288733/1000000)⟩, ⟨areaIndex (2,4,8),false,(150703/250000)⟩,
   ⟨areaIndex (2,3,8),true,(166217/500000)⟩, ⟨areaIndex (0,5,7),true,(156001/500000)⟩, ⟨areaIndex (0,4,5),true,(390223/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[143, 22, 194, 9, 30, 38],⟨areaIndex (1,5,8),true,(25069/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[170, 40, 8, 197, 13, 6],⟨areaIndex (0,2,7),true,(180927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[33, 184, 21, 196, 7, 12],⟨areaIndex (0,5,8),true,(15767/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[34, 185, 22, 197, 40, 3],⟨areaIndex (3,5,8),true,(8703/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[35, 186, 23, 198, 197, 21],⟨areaIndex (5,8,9),true,(30643/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[173, 0, 11, 199, 173],⟨areaIndex (2,8,9),false,(6641/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 186, 144, 25, 43, 2, 32],⟨areaIndex (3,5,7),true,(263473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[1, 187, 145, 26, 43, 28, 32],⟨areaIndex (4,5,7),true,(135637/500000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 190],⟨areaIndex (1,3,5),true,(142793/200000)⟩⟩, .regular ⟨.polynomial 27,[12, 191],⟨areaIndex (2,3,5),true,(142793/200000)⟩⟩,
   .regular ⟨.polynomial 28,[23, 192],⟨areaIndex (2,4,5),true,(181089/250000)⟩⟩, .regular ⟨.polynomial 40,[9, 27, 207],⟨areaIndex (0,2,4),true,(213809/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(213809/500000)⟩, ⟨areaIndex (2,4,5),true,(181089/250000)⟩, ⟨areaIndex (2,3,5),true,(142793/200000)⟩,
   ⟨areaIndex (1,3,5),true,(142793/200000)⟩, ⟨areaIndex (4,5,7),true,(135637/500000)⟩, ⟨areaIndex (3,5,7),true,(263473/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(6641/10000)⟩, ⟨areaIndex (5,8,9),true,(30643/200000)⟩, ⟨areaIndex (3,5,8),true,(8703/50000)⟩,
   ⟨areaIndex (0,5,8),true,(15767/125000)⟩, ⟨areaIndex (0,2,7),true,(180927/1000000)⟩, ⟨areaIndex (1,5,8),true,(25069/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 41,[9, 27, 194],⟨areaIndex (0,5,7),true,(317633/1000000)⟩⟩, .regular ⟨.polynomial 48,[12, 214, 195],⟨areaIndex (1,5,7),true,(71569/250000)⟩⟩,
   .regular ⟨.polynomial 0,[183, 210, 6],⟨areaIndex (2,5,7),false,(15883/31250)⟩⟩, .regular ⟨.polynomial 2,[237, 208, 20, 224, 191],⟨areaIndex (1,2,5),true,(36323/250000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 23, 21, 212, 185],⟨areaIndex (0,2,7),true,(183097/1000000)⟩⟩, .regular ⟨.polynomial 3,[217, 24, 7, 213, 186],⟨areaIndex (2,3,7),true,(2957/25000)⟩⟩,
   .regular ⟨.polynomial 4,[218, 211, 216, 7, 161],⟨areaIndex (2,4,9),true,(171807/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 207, 217, 210, 23],⟨areaIndex (3,5,9),true,(135001/500000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 208, 1, 211, 24],⟨areaIndex (4,5,9),true,(299847/1000000)⟩⟩, .regular ⟨.polynomial 33,[26, 203, 8, 215, 6],⟨areaIndex (0,5,8),true,(64761/500000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 18, 13, 216, 165],⟨areaIndex (1,5,8),true,(101089/1000000)⟩⟩, .regular ⟨.polynomial 9,[13, 205, 217, 16, 8],⟨areaIndex (3,5,8),true,(3577/20000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(3577/20000)⟩, ⟨areaIndex (1,5,8),true,(101089/1000000)⟩, ⟨areaIndex (0,5,8),true,(64761/500000)⟩,
   ⟨areaIndex (4,5,9),true,(299847/1000000)⟩, ⟨areaIndex (3,5,9),true,(135001/500000)⟩, ⟨areaIndex (2,4,9),true,(171807/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(2957/25000)⟩, ⟨areaIndex (0,2,7),true,(183097/1000000)⟩, ⟨areaIndex (1,2,5),true,(36323/250000)⟩,
   ⟨areaIndex (2,5,7),false,(15883/31250)⟩, ⟨areaIndex (1,5,7),true,(71569/250000)⟩, ⟨areaIndex (0,5,7),true,(317633/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 10,[13, 206, 218, 16, 9],⟨areaIndex (4,5,8),true,(182179/1000000)⟩⟩, .regular ⟨.polynomial 11,[219, 42, 218, 207, 10],⟨areaIndex (5,8,9),true,(156077/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[33, 241, 208, 14, 220, 42, 201],⟨areaIndex (2,7,8),true,(1649/15625)⟩⟩, .regular ⟨.polynomial 35,[7, 237, 220, 233, 225, 13, 170],⟨areaIndex (1,7,9),true,(64099/500000)⟩⟩,
   .regular ⟨.polynomial 14,[210, 9, 208, 17, 2, 224, 36],⟨areaIndex (5,7,9),true,(5073/31250)⟩⟩, .regular ⟨.polynomial 36,[247, 36, 30, 34, 245, 18, 172],⟨areaIndex (0,4,7),true,(2451/15625)⟩⟩,
   .regular ⟨.polynomial 49,[0, 224, 43, 35, 245, 37, 199],⟨areaIndex (0,7,8),true,(103177/1000000)⟩⟩, .regular ⟨.polynomial 17,[20, 211, 10, 4, 12, 213, 199],⟨areaIndex (4,7,8),true,(31579/250000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 2, 228],⟨areaIndex (0,2,4),true,(432961/1000000)⟩⟩, .regular ⟨.polynomial 19,[248, 11, 8],⟨areaIndex (0,4,5),true,(404701/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 3, 216],⟨areaIndex (0,5,7),true,(325699/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 236, 217],⟨areaIndex (1,5,7),true,(287089/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(287089/1000000)⟩, ⟨areaIndex (0,5,7),true,(325699/1000000)⟩, ⟨areaIndex (0,4,5),true,(404701/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(432961/1000000)⟩, ⟨areaIndex (4,7,8),true,(31579/250000)⟩, ⟨areaIndex (0,7,8),true,(103177/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(2451/15625)⟩, ⟨areaIndex (5,7,9),true,(5073/31250)⟩, ⟨areaIndex (1,7,9),true,(64099/500000)⟩,
   ⟨areaIndex (2,7,8),true,(1649/15625)⟩, ⟨areaIndex (5,8,9),true,(156077/1000000)⟩, ⟨areaIndex (4,5,8),true,(182179/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 46,[18, 9, 39],⟨areaIndex (2,3,8),true,(337931/1000000)⟩⟩, .regular ⟨.polynomial 50,[206, 231, 12],⟨areaIndex (2,4,8),false,(597351/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[232, 11, 220],⟨areaIndex (2,5,7),true,(18221/62500)⟩⟩, .regular ⟨.polynomial 22,[12, 177, 219],⟨areaIndex (2,8,9),true,(21749/62500)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (0,2,5),true,(404701/1000000)⟩⟩, .regular ⟨.polynomial 25,[30],⟨areaIndex (2,3,4),false,(68911/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[217, 17, 20, 257, 258, 43, 35],⟨areaIndex (3,7,8),true,(115353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[215, 14, 15, 7, 251, 234, 231],⟨areaIndex (3,4,7),true,(103121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[187, 20, 238, 7, 28, 35],⟨areaIndex (1,5,8),true,(3183/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[214, 37, 6, 241, 12, 4],⟨areaIndex (0,2,7),true,(187799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[215, 38, 7, 242, 214, 25],⟨areaIndex (5,7,9),false,(20447/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[32, 229, 20, 241, 6, 12],⟨areaIndex (0,5,8),true,(133647/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(133647/1000000)⟩, ⟨areaIndex (5,7,9),false,(20447/50000)⟩, ⟨areaIndex (0,2,7),true,(187799/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(3183/31250)⟩, ⟨areaIndex (3,4,7),true,(103121/1000000)⟩, ⟨areaIndex (3,7,8),true,(115353/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(68911/250000)⟩, ⟨areaIndex (0,2,5),true,(404701/1000000)⟩, ⟨areaIndex (2,8,9),true,(21749/62500)⟩,
   ⟨areaIndex (2,5,7),true,(18221/62500)⟩, ⟨areaIndex (2,4,8),false,(597351/1000000)⟩, ⟨areaIndex (2,3,8),true,(337931/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[33, 230, 21, 242, 241, 19],⟨areaIndex (5,8,9),true,(156691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[217, 0, 9, 243, 217],⟨areaIndex (2,8,9),false,(41289/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 230, 188, 23, 40, 26, 30],⟨areaIndex (3,5,7),true,(268743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[1, 231, 189, 24, 40, 26, 30],⟨areaIndex (4,5,7),true,(138651/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 234],⟨areaIndex (1,3,5),true,(715203/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 235],⟨areaIndex (2,3,5),true,(715203/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 236],⟨areaIndex (2,4,5),true,(363083/500000)⟩⟩, .regular ⟨.polynomial 40,[9, 25, 251],⟨areaIndex (0,2,4),true,(437663/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 25, 238],⟨areaIndex (0,5,7),true,(10307/31250)⟩⟩, .regular ⟨.polynomial 48,[12, 258, 239],⟨areaIndex (1,5,7),true,(17991/62500)⟩⟩,
   .regular ⟨.polynomial 0,[227, 254, 6],⟨areaIndex (2,5,7),false,(125557/250000)⟩⟩, .regular ⟨.polynomial 2,[281, 252, 18, 268, 235],⟨areaIndex (1,2,5),true,(4601/31250)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(4601/31250)⟩, ⟨areaIndex (2,5,7),false,(125557/250000)⟩, ⟨areaIndex (1,5,7),true,(17991/62500)⟩,
   ⟨areaIndex (0,5,7),true,(10307/31250)⟩, ⟨areaIndex (0,2,4),true,(437663/1000000)⟩, ⟨areaIndex (2,4,5),true,(363083/500000)⟩,
   ⟨areaIndex (2,3,5),true,(715203/1000000)⟩, ⟨areaIndex (1,3,5),true,(715203/1000000)⟩, ⟨areaIndex (4,5,7),true,(138651/500000)⟩,
   ⟨areaIndex (3,5,7),true,(268743/1000000)⟩, ⟨areaIndex (2,8,9),false,(41289/62500)⟩, ⟨areaIndex (5,8,9),true,(156691/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 43,[4, 21, 19, 256, 229],⟨areaIndex (0,2,7),true,(18937/100000)⟩⟩, .regular ⟨.polynomial 3,[261, 22, 7, 257, 230],⟨areaIndex (2,3,7),true,(59411/500000)⟩⟩,
   .regular ⟨.polynomial 4,[262, 255, 260, 7, 205],⟨areaIndex (2,4,9),true,(21499/125000)⟩⟩, .regular ⟨.polynomial 31,[9, 251, 261, 254, 21],⟨areaIndex (3,5,9),true,(6817/25000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 252, 1, 255, 22],⟨areaIndex (4,5,9),true,(303031/1000000)⟩⟩, .regular ⟨.polynomial 33,[24, 247, 8, 259, 6],⟨areaIndex (0,5,8),true,(27203/200000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 42, 13, 260, 209],⟨areaIndex (1,5,8),true,(51183/500000)⟩⟩, .regular ⟨.polynomial 9,[13, 249, 261, 16, 8],⟨areaIndex (3,5,8),true,(91101/500000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 250, 262, 16, 9],⟨areaIndex (4,5,8),true,(185817/1000000)⟩⟩, .regular ⟨.polynomial 11,[263, 40, 262, 251, 10],⟨areaIndex (5,8,9),true,(158571/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 250, 42, 252, 23],⟨areaIndex (1,7,8),true,(94617/1000000)⟩⟩, .regular ⟨.polynomial 45,[32, 286, 253, 15, 265, 41, 246],⟨areaIndex (2,7,8),true,(107479/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(107479/1000000)⟩, ⟨areaIndex (1,7,8),true,(94617/1000000)⟩, ⟨areaIndex (5,8,9),true,(158571/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(185817/1000000)⟩, ⟨areaIndex (3,5,8),true,(91101/500000)⟩, ⟨areaIndex (1,5,8),true,(51183/500000)⟩,
   ⟨areaIndex (0,5,8),true,(27203/200000)⟩, ⟨areaIndex (4,5,9),true,(303031/1000000)⟩, ⟨areaIndex (3,5,9),true,(6817/25000)⟩,
   ⟨areaIndex (2,4,9),true,(21499/125000)⟩, ⟨areaIndex (2,3,7),true,(59411/500000)⟩, ⟨areaIndex (0,2,7),true,(18937/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 35,[8, 282, 265, 278, 270, 14, 215],⟨areaIndex (1,7,9),true,(64317/500000)⟩⟩, .regular ⟨.polynomial 14,[255, 10, 253, 18, 3, 269, 35],⟨areaIndex (5,7,9),true,(164519/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[292, 35, 30, 33, 290, 19, 217],⟨areaIndex (0,4,7),true,(39789/250000)⟩⟩, .regular ⟨.polynomial 49,[0, 269, 43, 34, 290, 36, 244],⟨areaIndex (0,7,8),true,(53313/500000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 256, 11, 4, 13, 258, 244],⟨areaIndex (4,7,8),true,(7971/62500)⟩⟩, .regular ⟨.polynomial 38,[16, 2, 273],⟨areaIndex (0,2,4),true,(220763/500000)⟩⟩,
   .regular ⟨.polynomial 19,[293, 12, 9],⟨areaIndex (0,4,5),true,(25927/62500)⟩⟩, .regular ⟨.polynomial 39,[13, 3, 261],⟨areaIndex (0,5,7),true,(335641/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 9, 262],⟨areaIndex (1,5,7),true,(289983/1000000)⟩⟩, .regular ⟨.polynomial 46,[19, 9, 38],⟨areaIndex (2,3,8),true,(170827/500000)⟩⟩,
   .regular ⟨.polynomial 50,[251, 276, 13],⟨areaIndex (2,4,8),false,(593713/1000000)⟩⟩, .regular ⟨.polynomial 47,[277, 11, 265],⟨areaIndex (2,5,7),true,(293479/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(293479/1000000)⟩, ⟨areaIndex (2,4,8),false,(593713/1000000)⟩, ⟨areaIndex (2,3,8),true,(170827/500000)⟩,
   ⟨areaIndex (1,5,7),true,(289983/1000000)⟩, ⟨areaIndex (0,5,7),true,(335641/1000000)⟩, ⟨areaIndex (0,4,5),true,(25927/62500)⟩,
   ⟨areaIndex (0,2,4),true,(220763/500000)⟩, ⟨areaIndex (4,7,8),true,(7971/62500)⟩, ⟨areaIndex (0,7,8),true,(53313/500000)⟩,
   ⟨areaIndex (0,4,7),true,(39789/250000)⟩, ⟨areaIndex (5,7,9),true,(164519/1000000)⟩, ⟨areaIndex (1,7,9),true,(64317/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 53,[0, 252, 10],⟨areaIndex (2,7,9),false,(452317/1000000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (0,2,5),true,(25927/62500)⟩⟩,
   .regular ⟨.polynomial 25,[31],⟨areaIndex (2,3,4),false,(136917/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[262, 18, 21, 302, 303, 43, 36],⟨areaIndex (3,7,8),true,(116113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[260, 14, 15, 7, 296, 279, 276],⟨areaIndex (3,4,7),true,(103257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[232, 21, 283, 7, 29, 36],⟨areaIndex (1,5,8),true,(10291/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[259, 38, 6, 286, 12, 4],⟨areaIndex (0,2,7),true,(48181/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[260, 39, 7, 287, 259, 26],⟨areaIndex (5,7,9),false,(202587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[33, 274, 20, 286, 6, 12],⟨areaIndex (0,5,8),true,(17371/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[34, 275, 21, 287, 261, 8],⟨areaIndex (2,8,9),false,(328469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 274, 232, 22, 40, 26, 30],⟨areaIndex (3,5,7),true,(272459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[1, 275, 233, 23, 40, 26, 30],⟨areaIndex (4,5,7),true,(17593/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(17593/62500)⟩, ⟨areaIndex (3,5,7),true,(272459/1000000)⟩, ⟨areaIndex (2,8,9),false,(328469/500000)⟩,
   ⟨areaIndex (0,5,8),true,(17371/125000)⟩, ⟨areaIndex (5,7,9),false,(202587/500000)⟩, ⟨areaIndex (0,2,7),true,(48181/250000)⟩,
   ⟨areaIndex (1,5,8),true,(10291/100000)⟩, ⟨areaIndex (3,4,7),true,(103257/1000000)⟩, ⟨areaIndex (3,7,8),true,(116113/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(136917/500000)⟩, ⟨areaIndex (0,2,5),true,(25927/62500)⟩, ⟨areaIndex (2,7,9),false,(452317/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 26,[8, 278],⟨areaIndex (1,3,5),true,(715963/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 279],⟨areaIndex (2,3,5),true,(715963/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 280],⟨areaIndex (2,4,5),true,(363693/500000)⟩⟩, .regular ⟨.polynomial 40,[8, 24, 295],⟨areaIndex (0,2,4),true,(5561/12500)⟩⟩,
   .regular ⟨.polynomial 41,[7, 24, 282],⟨areaIndex (0,5,7),true,(169297/500000)⟩⟩, .regular ⟨.polynomial 48,[11, 30, 283],⟨areaIndex (1,5,7),true,(290527/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[271, 298, 6],⟨areaIndex (2,5,7),false,(249021/500000)⟩⟩, .regular ⟨.polynomial 2,[325, 296, 17, 312, 279],⟨areaIndex (1,2,5),true,(148589/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 20, 18, 300, 273],⟨areaIndex (0,2,7),true,(48463/250000)⟩⟩, .regular ⟨.polynomial 3,[305, 21, 7, 301, 274],⟨areaIndex (2,3,7),true,(119187/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[306, 299, 304, 7, 249],⟨areaIndex (2,4,9),true,(86059/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 295, 305, 298, 20],⟨areaIndex (3,5,9),true,(274741/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(274741/1000000)⟩, ⟨areaIndex (2,4,9),true,(86059/500000)⟩, ⟨areaIndex (2,3,7),true,(119187/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(48463/250000)⟩, ⟨areaIndex (1,2,5),true,(148589/1000000)⟩, ⟨areaIndex (2,5,7),false,(249021/500000)⟩,
   ⟨areaIndex (1,5,7),true,(290527/1000000)⟩, ⟨areaIndex (0,5,7),true,(169297/500000)⟩, ⟨areaIndex (0,2,4),true,(5561/12500)⟩,
   ⟨areaIndex (2,4,5),true,(363693/500000)⟩, ⟨areaIndex (2,3,5),true,(715963/1000000)⟩, ⟨areaIndex (1,3,5),true,(715963/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 32,[9, 296, 1, 299, 21],⟨areaIndex (4,5,9),true,(305491/1000000)⟩⟩, .regular ⟨.polynomial 33,[23, 291, 8, 303, 6],⟨areaIndex (0,5,8),true,(8793/62500)⟩⟩,
   .regular ⟨.polynomial 44,[6, 42, 13, 304, 253],⟨areaIndex (1,5,8),true,(103261/1000000)⟩⟩, .regular ⟨.polynomial 9,[13, 293, 305, 16, 8],⟨areaIndex (3,5,8),true,(184569/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 294, 306, 16, 9],⟨areaIndex (4,5,8),true,(47097/250000)⟩⟩, .regular ⟨.polynomial 11,[307, 39, 306, 295, 10],⟨areaIndex (5,8,9),true,(20039/125000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 294, 41, 296, 22],⟨areaIndex (1,7,8),true,(9621/100000)⟩⟩, .regular ⟨.polynomial 45,[31, 330, 297, 15, 309, 40, 290],⟨areaIndex (2,7,8),true,(27217/250000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 326, 309, 322, 314, 14, 259],⟨areaIndex (1,7,9),true,(807/6250)⟩⟩, .regular ⟨.polynomial 14,[299, 10, 297, 18, 3, 313, 34],⟨areaIndex (5,7,9),true,(16601/100000)⟩⟩,
   .regular ⟨.polynomial 36,[336, 34, 29, 32, 334, 19, 261],⟨areaIndex (0,4,7),true,(160753/1000000)⟩⟩, .regular ⟨.polynomial 49,[0, 313, 42, 33, 334, 35, 288],⟨areaIndex (0,7,8),true,(2181/20000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(2181/20000)⟩, ⟨areaIndex (0,4,7),true,(160753/1000000)⟩, ⟨areaIndex (5,7,9),true,(16601/100000)⟩,
   ⟨areaIndex (1,7,9),true,(807/6250)⟩, ⟨areaIndex (2,7,8),true,(27217/250000)⟩, ⟨areaIndex (1,7,8),true,(9621/100000)⟩,
   ⟨areaIndex (5,8,9),true,(20039/125000)⟩, ⟨areaIndex (4,5,8),true,(47097/250000)⟩, ⟨areaIndex (3,5,8),true,(184569/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(103261/1000000)⟩, ⟨areaIndex (0,5,8),true,(8793/62500)⟩, ⟨areaIndex (4,5,9),true,(305491/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 17,[21, 300, 11, 4, 13, 302, 288],⟨areaIndex (4,7,8),true,(12843/100000)⟩⟩, .regular ⟨.polynomial 38,[16, 2, 317],⟨areaIndex (0,2,4),true,(89521/200000)⟩⟩,
   .regular ⟨.polynomial 19,[337, 12, 9],⟨areaIndex (0,4,5),true,(105519/250000)⟩⟩, .regular ⟨.polynomial 39,[13, 3, 305],⟨areaIndex (0,5,7),true,(171369/500000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 9, 306],⟨areaIndex (1,5,7),true,(292471/1000000)⟩⟩, .regular ⟨.polynomial 46,[19, 9, 37],⟨areaIndex (2,3,8),true,(43021/125000)⟩⟩,
   .regular ⟨.polynomial 50,[295, 320, 13],⟨areaIndex (2,4,8),false,(295571/500000)⟩⟩, .regular ⟨.polynomial 47,[321, 11, 309],⟨areaIndex (2,5,7),true,(73717/250000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 296, 10],⟨areaIndex (2,7,9),false,(449437/1000000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (0,2,5),true,(105519/250000)⟩⟩,
   .regular ⟨.polynomial 25,[31],⟨areaIndex (2,3,4),false,(136307/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[306, 18, 21, 346, 347, 42, 36],⟨areaIndex (3,7,8),true,(2333/20000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(2333/20000)⟩, ⟨areaIndex (2,3,4),false,(136307/500000)⟩, ⟨areaIndex (0,2,5),true,(105519/250000)⟩,
   ⟨areaIndex (2,7,9),false,(449437/1000000)⟩, ⟨areaIndex (2,5,7),true,(73717/250000)⟩, ⟨areaIndex (2,4,8),false,(295571/500000)⟩,
   ⟨areaIndex (2,3,8),true,(43021/125000)⟩, ⟨areaIndex (1,5,7),true,(292471/1000000)⟩, ⟨areaIndex (0,5,7),true,(171369/500000)⟩,
   ⟨areaIndex (0,4,5),true,(105519/250000)⟩, ⟨areaIndex (0,2,4),true,(89521/200000)⟩, ⟨areaIndex (4,7,8),true,(12843/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[304, 14, 15, 7, 340, 323, 320],⟨areaIndex (3,4,7),true,(2067/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[276, 21, 327, 7, 29, 36],⟨areaIndex (1,5,8),true,(3239/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[303, 38, 6, 330, 12, 4],⟨areaIndex (0,2,7),true,(196253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[304, 39, 7, 331, 304],⟨areaIndex (4,5,7),false,(242331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[305, 40, 8, 332, 304, 27],⟨areaIndex (5,7,9),false,(402411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[34, 319, 21, 331, 7, 13],⟨areaIndex (0,5,8),true,(71407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[35, 320, 22, 332, 306, 9],⟨areaIndex (2,8,9),false,(654271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 319, 277, 23, 41, 27, 31],⟨areaIndex (3,5,7),true,(275107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[1, 320, 278, 24, 41, 27, 31],⟨areaIndex (4,5,7),true,(35561/125000)⟩⟩, .regular ⟨.polynomial 26,[9, 323],⟨areaIndex (1,3,5),true,(1433/2000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 324],⟨areaIndex (2,3,5),true,(1433/2000)⟩⟩, .regular ⟨.polynomial 28,[22, 325],⟨areaIndex (2,4,5),true,(18207/25000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(18207/25000)⟩, ⟨areaIndex (2,3,5),true,(1433/2000)⟩, ⟨areaIndex (1,3,5),true,(1433/2000)⟩,
   ⟨areaIndex (4,5,7),true,(35561/125000)⟩, ⟨areaIndex (3,5,7),true,(275107/1000000)⟩, ⟨areaIndex (2,8,9),false,(654271/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(71407/500000)⟩, ⟨areaIndex (5,7,9),false,(402411/1000000)⟩, ⟨areaIndex (4,5,7),false,(242331/500000)⟩,
   ⟨areaIndex (0,2,7),true,(196253/1000000)⟩, ⟨areaIndex (1,5,8),true,(3239/31250)⟩, ⟨areaIndex (3,4,7),true,(2067/20000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 40,[9, 25, 340],⟨areaIndex (0,2,4),true,(225003/500000)⟩⟩, .regular ⟨.polynomial 54,[360, 7, 32],⟨areaIndex (0,4,5),true,(212101/500000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 26, 328],⟨areaIndex (0,5,7),true,(10777/31250)⟩⟩, .regular ⟨.polynomial 48,[13, 32, 329],⟨areaIndex (1,5,7),true,(146429/500000)⟩⟩,
   .regular ⟨.polynomial 0,[317, 344, 7],⟨areaIndex (2,5,7),false,(247521/500000)⟩⟩, .regular ⟨.polynomial 2,[371, 342, 19, 358, 325],⟨areaIndex (1,2,5),true,(3739/25000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 22, 20, 346, 319],⟨areaIndex (0,2,7),true,(39413/200000)⟩⟩, .regular ⟨.polynomial 3,[351, 23, 8, 347, 320],⟨areaIndex (2,3,7),true,(119447/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[352, 345, 350, 8, 295],⟨areaIndex (2,4,9),true,(172209/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 341, 351, 344, 22],⟨areaIndex (3,5,9),true,(138077/500000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 21, 35, 345, 18],⟨areaIndex (0,3,4),true,(121303/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 343, 2, 346, 24],⟨areaIndex (4,5,9),true,(153597/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(153597/500000)⟩, ⟨areaIndex (0,3,4),true,(121303/1000000)⟩, ⟨areaIndex (3,5,9),true,(138077/500000)⟩,
   ⟨areaIndex (2,4,9),true,(172209/1000000)⟩, ⟨areaIndex (2,3,7),true,(119447/1000000)⟩, ⟨areaIndex (0,2,7),true,(39413/200000)⟩,
   ⟨areaIndex (1,2,5),true,(3739/25000)⟩, ⟨areaIndex (2,5,7),false,(247521/500000)⟩, ⟨areaIndex (1,5,7),true,(146429/500000)⟩,
   ⟨areaIndex (0,5,7),true,(10777/31250)⟩, ⟨areaIndex (0,4,5),true,(212101/500000)⟩, ⟨areaIndex (0,2,4),true,(225003/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 33,[26, 338, 9, 350, 7],⟨areaIndex (0,5,8),true,(144079/1000000)⟩⟩, .regular ⟨.polynomial 44,[7, 45, 15, 351, 300],⟨areaIndex (1,5,8),true,(103901/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 340, 352, 18, 9],⟨areaIndex (3,5,8),true,(93143/500000)⟩⟩, .regular ⟨.polynomial 10,[15, 341, 353, 18, 10],⟨areaIndex (4,5,8),true,(190261/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[354, 42, 353, 342, 11],⟨areaIndex (5,8,9),true,(161563/1000000)⟩⟩, .regular ⟨.polynomial 52,[13, 341, 44, 343, 24],⟨areaIndex (1,7,8),true,(48761/500000)⟩⟩,
   .regular ⟨.polynomial 45,[34, 377, 344, 17, 356, 43, 337],⟨areaIndex (2,7,8),true,(27463/250000)⟩⟩, .regular ⟨.polynomial 35,[9, 373, 356, 369, 361, 15, 306],⟨areaIndex (1,7,9),true,(129503/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[346, 11, 344, 20, 3, 360, 37],⟨areaIndex (5,7,9),true,(41771/250000)⟩⟩, .regular ⟨.polynomial 36,[10, 37, 32, 35, 381, 21, 308],⟨areaIndex (0,4,7),true,(32441/200000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 360, 45, 36, 381, 38, 335],⟨areaIndex (0,7,8),true,(27711/250000)⟩⟩, .regular ⟨.polynomial 17,[23, 347, 11, 4, 14, 349, 335],⟨areaIndex (4,7,8),true,(64533/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(64533/500000)⟩, ⟨areaIndex (0,7,8),true,(27711/250000)⟩, ⟨areaIndex (0,4,7),true,(32441/200000)⟩,
   ⟨areaIndex (5,7,9),true,(41771/250000)⟩, ⟨areaIndex (1,7,9),true,(129503/1000000)⟩, ⟨areaIndex (2,7,8),true,(27463/250000)⟩,
   ⟨areaIndex (1,7,8),true,(48761/500000)⟩, ⟨areaIndex (5,8,9),true,(161563/1000000)⟩, ⟨areaIndex (4,5,8),true,(190261/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93143/500000)⟩, ⟨areaIndex (1,5,8),true,(103901/1000000)⟩, ⟨areaIndex (0,5,8),true,(144079/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 38,[17, 2, 364],⟨areaIndex (0,2,4),true,(45227/100000)⟩⟩, .regular ⟨.polynomial 19,[384, 12, 9],⟨areaIndex (0,4,5),true,(21367/50000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 3, 352],⟨areaIndex (0,5,7),true,(347923/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 9, 353],⟨areaIndex (1,5,7),true,(294423/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 9, 40],⟨areaIndex (2,3,8),true,(345949/1000000)⟩⟩, .regular ⟨.polynomial 50,[342, 367, 13],⟨areaIndex (2,4,8),false,(589269/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[368, 11, 356],⟨areaIndex (2,5,7),true,(73963/250000)⟩⟩, .regular ⟨.polynomial 53,[0, 343, 10],⟨areaIndex (2,7,9),false,(447379/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (0,2,5),true,(21367/50000)⟩⟩, .regular ⟨.polynomial 25,[33],⟨areaIndex (2,3,4),false,(6793/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[353, 18, 21, 393, 394, 45, 38],⟨areaIndex (3,7,8),true,(58517/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[351, 14, 15, 7, 387, 370, 367],⟨areaIndex (3,4,7),true,(103417/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(103417/1000000)⟩, ⟨areaIndex (3,7,8),true,(58517/500000)⟩, ⟨areaIndex (2,3,4),false,(6793/25000)⟩,
   ⟨areaIndex (0,2,5),true,(21367/50000)⟩, ⟨areaIndex (2,7,9),false,(447379/1000000)⟩, ⟨areaIndex (2,5,7),true,(73963/250000)⟩,
   ⟨areaIndex (2,4,8),false,(589269/1000000)⟩, ⟨areaIndex (2,3,8),true,(345949/1000000)⟩, ⟨areaIndex (1,5,7),true,(294423/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(347923/1000000)⟩, ⟨areaIndex (0,4,5),true,(21367/50000)⟩, ⟨areaIndex (0,2,4),true,(45227/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[323, 21, 374, 7, 30, 38],⟨areaIndex (1,5,8),true,(13023/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[350, 40, 6, 377, 12, 4],⟨areaIndex (0,2,7),true,(198901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[351, 41, 7, 378, 351],⟨areaIndex (4,5,7),false,(241839/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[352, 42, 8, 379, 351, 27],⟨areaIndex (5,7,9),false,(400463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[35, 366, 21, 378, 7, 13],⟨areaIndex (0,5,8),true,(145643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[36, 367, 22, 379, 353, 9],⟨areaIndex (2,8,9),false,(652333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 366, 324, 23, 43, 27, 32],⟨areaIndex (3,5,7),true,(277009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[1, 367, 325, 24, 43, 27, 31],⟨areaIndex (4,5,7),true,(57331/200000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 370],⟨areaIndex (1,3,5),true,(179221/250000)⟩⟩, .regular ⟨.polynomial 27,[10, 371],⟨areaIndex (2,3,5),true,(179221/250000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 372],⟨areaIndex (2,4,5),true,(182229/250000)⟩⟩, .regular ⟨.polynomial 40,[9, 25, 387],⟨areaIndex (0,2,4),true,(227053/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(227053/500000)⟩, ⟨areaIndex (2,4,5),true,(182229/250000)⟩, ⟨areaIndex (2,3,5),true,(179221/250000)⟩,
   ⟨areaIndex (1,3,5),true,(179221/250000)⟩, ⟨areaIndex (4,5,7),true,(57331/200000)⟩, ⟨areaIndex (3,5,7),true,(277009/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(652333/1000000)⟩, ⟨areaIndex (0,5,8),true,(145643/1000000)⟩, ⟨areaIndex (5,7,9),false,(400463/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(241839/500000)⟩, ⟨areaIndex (0,2,7),true,(198901/1000000)⟩, ⟨areaIndex (1,5,8),true,(13023/125000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 54,[407, 7, 32],⟨areaIndex (0,4,5),true,(53613/125000)⟩⟩, .regular ⟨.polynomial 41,[8, 26, 375],⟨areaIndex (0,5,7),true,(349487/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[367, 400, 7],⟨areaIndex (1,5,7),false,(620149/1000000)⟩⟩, .regular ⟨.polynomial 48,[14, 33, 377],⟨areaIndex (1,5,7),true,(147353/500000)⟩⟩,
   .regular ⟨.polynomial 0,[365, 392, 8],⟨areaIndex (2,5,7),false,(3943/8000)⟩⟩, .regular ⟨.polynomial 2,[419, 390, 20, 406, 373],⟨areaIndex (1,2,5),true,(75133/500000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 23, 21, 394, 367],⟨areaIndex (0,2,7),true,(49881/250000)⟩⟩, .regular ⟨.polynomial 4,[399, 392, 397, 8, 342],⟨areaIndex (2,4,9),true,(86137/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 388, 398, 391, 22],⟨areaIndex (3,5,9),true,(138597/500000)⟩⟩, .regular ⟨.polynomial 55,[8, 21, 35, 392, 18],⟨areaIndex (0,3,4),true,(122893/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 390, 2, 393, 24],⟨areaIndex (4,5,9),true,(77111/250000)⟩⟩, .regular ⟨.polynomial 33,[26, 385, 9, 397, 6],⟨areaIndex (0,5,8),true,(73289/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(73289/500000)⟩, ⟨areaIndex (4,5,9),true,(77111/250000)⟩, ⟨areaIndex (0,3,4),true,(122893/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(138597/500000)⟩, ⟨areaIndex (2,4,9),true,(86137/500000)⟩, ⟨areaIndex (0,2,7),true,(49881/250000)⟩,
   ⟨areaIndex (1,2,5),true,(75133/500000)⟩, ⟨areaIndex (2,5,7),false,(3943/8000)⟩, ⟨areaIndex (1,5,7),true,(147353/500000)⟩,
   ⟨areaIndex (1,5,7),false,(620149/1000000)⟩, ⟨areaIndex (0,5,7),true,(349487/1000000)⟩, ⟨areaIndex (0,4,5),true,(53613/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 44,[6, 45, 15, 398, 347],⟨areaIndex (1,5,8),true,(6523/62500)⟩⟩, .regular ⟨.polynomial 10,[14, 387, 399, 17, 8],⟨areaIndex (4,5,8),true,(95813/500000)⟩⟩,
   .regular ⟨.polynomial 11,[400, 41, 399, 388, 9],⟨areaIndex (5,8,9),true,(40619/250000)⟩⟩, .regular ⟨.polynomial 52,[11, 387, 43, 389, 23],⟨areaIndex (1,7,8),true,(49257/500000)⟩⟩,
   .regular ⟨.polynomial 45,[33, 423, 390, 16, 402, 42, 383],⟨areaIndex (2,7,8),true,(22129/200000)⟩⟩, .regular ⟨.polynomial 35,[8, 419, 402, 415, 407, 13, 352],⟨areaIndex (1,7,9),true,(649/5000)⟩⟩,
   .regular ⟨.polynomial 14,[392, 10, 390, 19, 3, 406, 36],⟨areaIndex (5,7,9),true,(16787/100000)⟩⟩, .regular ⟨.polynomial 36,[9, 36, 31, 34, 427, 20, 354],⟨areaIndex (0,4,7),true,(163551/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 406, 44, 35, 427, 37, 381],⟨areaIndex (0,7,8),true,(112179/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 393, 10, 4, 13, 395, 381],⟨areaIndex (4,7,8),true,(129557/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 2, 410],⟨areaIndex (0,2,4),true,(18243/40000)⟩⟩, .regular ⟨.polynomial 19,[430, 11, 9],⟨areaIndex (0,4,5),true,(107801/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(107801/250000)⟩, ⟨areaIndex (0,2,4),true,(18243/40000)⟩, ⟨areaIndex (4,7,8),true,(129557/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(112179/1000000)⟩, ⟨areaIndex (0,4,7),true,(163551/1000000)⟩, ⟨areaIndex (5,7,9),true,(16787/100000)⟩,
   ⟨areaIndex (1,7,9),true,(649/5000)⟩, ⟨areaIndex (2,7,8),true,(22129/200000)⟩, ⟨areaIndex (1,7,8),true,(49257/500000)⟩,
   ⟨areaIndex (5,8,9),true,(40619/250000)⟩, ⟨areaIndex (4,5,8),true,(95813/500000)⟩, ⟨areaIndex (1,5,8),true,(6523/62500)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 39,[12, 3, 398],⟨areaIndex (0,5,7),true,(351757/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 9, 399],⟨areaIndex (1,5,7),true,(147941/500000)⟩⟩,
   .regular ⟨.polynomial 50,[387, 412, 12],⟨areaIndex (2,4,8),false,(9186/15625)⟩⟩, .regular ⟨.polynomial 21,[415, 10, 5],⟨areaIndex (2,4,8),true,(166601/500000)⟩⟩,
   .regular ⟨.polynomial 47,[414, 11, 402],⟨areaIndex (2,5,7),true,(59329/200000)⟩⟩, .regular ⟨.polynomial 53,[0, 389, 10],⟨areaIndex (2,7,9),false,(2229/5000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (0,2,5),true,(107801/250000)⟩⟩, .regular ⟨.polynomial 25,[32],⟨areaIndex (2,3,4),false,(67771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[399, 18, 20, 439, 440, 44, 37],⟨areaIndex (3,7,8),true,(117311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[30, 407, 17, 20, 433, 416, 45],⟨areaIndex (3,4,8),true,(12983/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[398, 15, 16, 8, 434, 417, 414],⟨areaIndex (3,4,7),true,(51733/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[396, 39, 6, 423, 12, 4],⟨areaIndex (0,2,7),true,(100509/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(100509/500000)⟩, ⟨areaIndex (3,4,7),true,(51733/500000)⟩, ⟨areaIndex (3,4,8),true,(12983/125000)⟩,
   ⟨areaIndex (3,7,8),true,(117311/1000000)⟩, ⟨areaIndex (2,3,4),false,(67771/250000)⟩, ⟨areaIndex (0,2,5),true,(107801/250000)⟩,
   ⟨areaIndex (2,7,9),false,(2229/5000)⟩, ⟨areaIndex (2,5,7),true,(59329/200000)⟩, ⟨areaIndex (2,4,8),true,(166601/500000)⟩,
   ⟨areaIndex (2,4,8),false,(9186/15625)⟩, ⟨areaIndex (1,5,7),true,(147941/500000)⟩, ⟨areaIndex (0,5,7),true,(351757/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[397, 40, 7, 424, 428, 38],⟨areaIndex (2,3,7),true,(119747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[398, 41, 8, 425, 398],⟨areaIndex (4,5,7),false,(96577/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[399, 24, 424, 10, 428, 418, 29],⟨areaIndex (3,8,9),true,(8167/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[34, 413, 22, 425, 8, 14],⟨areaIndex (0,5,8),true,(29547/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[35, 414, 23, 426, 400, 10],⟨areaIndex (2,8,9),false,(6509/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[0, 413, 371, 24, 42, 27, 30],⟨areaIndex (4,5,7),true,(288251/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 416],⟨areaIndex (2,3,5),true,(717161/1000000)⟩⟩, .regular ⟨.polynomial 28,[21, 417],⟨areaIndex (2,4,5),true,(729407/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[8, 452, 7],⟨areaIndex (0,2,3),true,(82753/200000)⟩⟩, .regular ⟨.polynomial 40,[9, 25, 433],⟨areaIndex (0,2,4),true,(457569/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[453, 6, 32],⟨areaIndex (0,4,5),true,(432361/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 26, 421],⟨areaIndex (0,5,7),true,(176457/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(176457/500000)⟩, ⟨areaIndex (0,4,5),true,(432361/1000000)⟩, ⟨areaIndex (0,2,4),true,(457569/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(82753/200000)⟩, ⟨areaIndex (2,4,5),true,(729407/1000000)⟩, ⟨areaIndex (2,3,5),true,(717161/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(288251/1000000)⟩, ⟨areaIndex (2,8,9),false,(6509/10000)⟩, ⟨areaIndex (0,5,8),true,(29547/200000)⟩,
   ⟨areaIndex (3,8,9),true,(8167/50000)⟩, ⟨areaIndex (4,5,7),false,(96577/200000)⟩, ⟨areaIndex (2,3,7),true,(119747/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 0,[409, 436, 6],⟨areaIndex (2,5,7),false,(491279/1000000)⟩⟩, .regular ⟨.polynomial 2,[463, 434, 18, 450, 417],⟨areaIndex (1,2,5),true,(150783/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 21, 19, 438, 411],⟨areaIndex (0,2,7),true,(100763/500000)⟩⟩, .regular ⟨.polynomial 3,[443, 22, 8, 439, 412],⟨areaIndex (2,3,7),true,(119777/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[444, 437, 442, 8, 387],⟨areaIndex (2,4,9),true,(6893/40000)⟩⟩, .regular ⟨.polynomial 57,[8, 433, 43, 443, 21],⟨areaIndex (0,3,9),true,(184109/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 434, 444, 437, 22],⟨areaIndex (3,5,9),true,(277939/1000000)⟩⟩, .regular ⟨.polynomial 55,[8, 20, 35, 438, 17],⟨areaIndex (0,3,4),true,(124139/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 436, 3, 439, 24],⟨areaIndex (4,5,9),true,(154677/500000)⟩⟩, .regular ⟨.polynomial 33,[26, 431, 9, 443, 8],⟨areaIndex (0,5,8),true,(74217/500000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 432, 444, 16, 9],⟨areaIndex (4,5,8),true,(48161/250000)⟩⟩, .regular ⟨.polynomial 11,[445, 40, 444, 433, 10],⟨areaIndex (5,8,9),true,(163153/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(163153/1000000)⟩, ⟨areaIndex (4,5,8),true,(48161/250000)⟩, ⟨areaIndex (0,5,8),true,(74217/500000)⟩,
   ⟨areaIndex (4,5,9),true,(154677/500000)⟩, ⟨areaIndex (0,3,4),true,(124139/1000000)⟩, ⟨areaIndex (3,5,9),true,(277939/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(184109/1000000)⟩, ⟨areaIndex (2,4,9),true,(6893/40000)⟩, ⟨areaIndex (2,3,7),true,(119777/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(100763/500000)⟩, ⟨areaIndex (1,2,5),true,(150783/1000000)⟩, ⟨areaIndex (2,5,7),false,(491279/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 45,[31, 467, 434, 14, 446, 40, 427],⟨areaIndex (2,7,8),true,(4453/40000)⟩⟩, .regular ⟨.polynomial 14,[435, 8, 433, 17, 1, 449, 34],⟨areaIndex (5,7,9),true,(168453/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 33, 27, 31, 470, 18, 397],⟨areaIndex (0,4,7),true,(164581/1000000)⟩⟩, .regular ⟨.polynomial 58,[7, 449, 29, 32, 470, 20, 424],⟨areaIndex (0,3,8),true,(141/1000)⟩⟩,
   .regular ⟨.polynomial 59,[0, 449, 25, 33, 10, 450, 399],⟨areaIndex (0,8,9),true,(10221/50000)⟩⟩, .regular ⟨.polynomial 49,[2, 451, 43, 34, 472, 36, 426],⟨areaIndex (0,7,8),true,(113187/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 438, 9, 5, 13, 440, 426],⟨areaIndex (4,7,8),true,(64977/500000)⟩⟩, .regular ⟨.polynomial 38,[16, 4, 455],⟨areaIndex (0,2,4),true,(459107/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[475, 10, 9],⟨areaIndex (0,4,5),true,(217039/500000)⟩⟩, .regular ⟨.polynomial 39,[11, 3, 443],⟨areaIndex (0,5,7),true,(354621/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 5, 10],⟨areaIndex (0,5,9),true,(516007/1000000)⟩⟩, .regular ⟨.polynomial 46,[19, 10, 38],⟨areaIndex (2,3,8),true,(348413/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(348413/1000000)⟩, ⟨areaIndex (0,5,9),true,(516007/1000000)⟩, ⟨areaIndex (0,5,7),true,(354621/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(217039/500000)⟩, ⟨areaIndex (0,2,4),true,(459107/1000000)⟩, ⟨areaIndex (4,7,8),true,(64977/500000)⟩,
   ⟨areaIndex (0,7,8),true,(113187/1000000)⟩, ⟨areaIndex (0,8,9),true,(10221/50000)⟩, ⟨areaIndex (0,3,8),true,(141/1000)⟩,
   ⟨areaIndex (0,4,7),true,(164581/1000000)⟩, ⟨areaIndex (5,7,9),true,(168453/1000000)⟩, ⟨areaIndex (2,7,8),true,(4453/40000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 21,[460, 11, 5],⟨areaIndex (2,4,8),true,(334279/1000000)⟩⟩, .regular ⟨.polynomial 47,[459, 12, 447],⟨areaIndex (2,5,7),true,(11893/40000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 434, 12],⟨areaIndex (2,7,9),false,(444537/1000000)⟩⟩, .regular ⟨.polynomial 22,[14, 405, 447],⟨areaIndex (2,8,9),true,(353773/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (0,2,5),true,(217039/500000)⟩⟩, .regular ⟨.polynomial 24,[34],⟨areaIndex (3,4,5),false,(282839/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[34],⟨areaIndex (2,3,4),false,(270593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[445, 19, 14, 21, 493, 29, 480],⟨areaIndex (1,2,8),true,(53221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[441, 38, 6, 468, 12, 3],⟨areaIndex (0,2,7),true,(202713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[442, 39, 7, 469, 2, 3],⟨areaIndex (3,4,7),false,(182413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[443, 40, 8, 470, 417, 465],⟨areaIndex (3,5,7),false,(93913/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[444, 41, 9, 471, 473, 463, 28],⟨areaIndex (3,7,9),true,(14089/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(14089/125000)⟩, ⟨areaIndex (3,5,7),false,(93913/200000)⟩, ⟨areaIndex (3,4,7),false,(182413/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(202713/1000000)⟩, ⟨areaIndex (1,2,8),true,(53221/500000)⟩, ⟨areaIndex (2,3,4),false,(270593/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(282839/1000000)⟩, ⟨areaIndex (0,2,5),true,(217039/500000)⟩, ⟨areaIndex (2,8,9),true,(353773/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(444537/1000000)⟩, ⟨areaIndex (2,5,7),true,(11893/40000)⟩, ⟨areaIndex (2,4,8),true,(334279/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[445, 42, 10, 472, 445],⟨areaIndex (4,5,7),false,(96441/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[446, 26, 471, 12, 17, 8],⟨areaIndex (0,2,8),true,(53809/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[447, 27, 472, 13, 476, 466, 31],⟨areaIndex (3,8,9),true,(40963/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[38, 461, 26, 473, 10, 17],⟨areaIndex (0,5,8),true,(74651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[39, 462, 27, 474, 448, 13],⟨areaIndex (2,8,9),false,(649819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[40, 463, 28, 475, 474, 27],⟨areaIndex (5,8,9),true,(163263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[1, 462, 420, 29, 46, 31, 33],⟨areaIndex (4,5,7),true,(144729/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(144729/500000)⟩, ⟨areaIndex (5,8,9),true,(163263/1000000)⟩, ⟨areaIndex (2,8,9),false,(649819/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(74651/500000)⟩, ⟨areaIndex (3,8,9),true,(40963/250000)⟩, ⟨areaIndex (0,2,8),true,(53809/250000)⟩,
   ⟨areaIndex (4,5,7),false,(96441/200000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(217039/500000)⟩,
   ⟨areaIndex (0,2,7),true,(202713/1000000)⟩, ⟨areaIndex (0,2,8),true,(53809/250000)⟩, ⟨areaIndex (0,3,8),true,(141/1000)⟩,
   ⟨areaIndex (0,3,9),true,(184109/1000000)⟩, ⟨areaIndex (0,4,5),true,(217039/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(354621/1000000)⟩, ⟨areaIndex (0,5,8),true,(74651/500000)⟩, ⟨areaIndex (0,5,9),true,(516007/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(113187/1000000)⟩, ⟨areaIndex (1,2,8),true,(53221/500000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),false,(270593/1000000)⟩, ⟨areaIndex (2,3,5),true,(717161/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,8),true,(348413/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(729407/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(334279/1000000)⟩, ⟨areaIndex (2,5,7),true,(11893/40000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,8,9),true,(353773/1000000)⟩, ⟨areaIndex (3,4,7),false,(182413/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(93913/200000)⟩, ⟨areaIndex (3,5,9),true,(277939/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(14089/125000)⟩, ⟨areaIndex (3,8,9),true,(40963/250000)⟩, ⟨areaIndex (4,5,7),true,(144729/500000)⟩,
   ⟨areaIndex (4,5,7),false,(96441/200000)⟩, ⟨areaIndex (4,5,8),true,(48161/250000)⟩, ⟨areaIndex (5,8,9),true,(163263/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmppppStage0
