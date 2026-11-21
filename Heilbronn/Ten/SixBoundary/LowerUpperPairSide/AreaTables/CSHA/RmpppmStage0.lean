module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpppmStage0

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,9),false,(65154706367/78500000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,8,9),false,(15290685683/20000000000)⟩, ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩, ⟨areaIndex (1,4,5),false,(87253/100000)⟩,
   ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩, ⟨areaIndex (0,5,9),false,(878701/1000000)⟩, ⟨areaIndex (0,4,5),false,(76669298353/100000000000)⟩,
   ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(87964404571/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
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
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (65154706367/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (87253/100000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 1 2 3 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 8 1 4 5 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 0 2 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 3 5 7 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 5 1 3 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 9 1 3 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 8 0 1 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 8 0 2 3 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 8 9 2 3 5 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,1,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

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

def relation28 : Relation := .fan (0,1,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,5,7) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (0,5,9) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,3,5) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,5,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (2,3,4) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,3,5) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,5,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,8,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 1 3 0 2 5 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 3 0 4 5 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 5 0 1 3 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 5 0 3 4 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 5 0 4 8 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 3 7 1 2 5 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 4 7 1 2 3 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,3,4,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,3,4,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,3,5) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (2,3,5,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 7 9 2 3 4 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 4 9 0 2 3 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,3,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,5,8,9)

def clause56 : Clause := [(relation56.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 29, 22],⟨areaIndex (2,3,8),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[1, 28, 16],⟨areaIndex (2,5,7),false,(144863/200000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 31, 16],⟨areaIndex (2,8,9),false,(144863/200000)⟩⟩, .regular ⟨.polynomial 3,[63, 31, 58, 49, 13],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 4,[58, 47, 57, 48, 16],⟨areaIndex (3,5,7),true,(110489/1000000)⟩⟩, .regular ⟨.polynomial 5,[63, 33, 53, 1, 9],⟨areaIndex (0,2,5),true,(48213/500000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 27, 34, 32, 8],⟨areaIndex (4,5,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 7,[42, 23, 36, 2, 5],⟨areaIndex (3,5,8),true,(51647/500000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 23, 36, 24, 6],⟨areaIndex (5,8,9),true,(12631/125000)⟩⟩, .regular ⟨.polynomial 9,[4, 69, 39, 68, 43, 67, 11],⟨areaIndex (0,1,7),true,(100233/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 67, 47, 61, 50, 59, 15],⟨areaIndex (0,8,9),true,(113699/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 54, 41, 70, 61, 58, 17],⟨areaIndex (0,2,7),true,(28469/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(28469/250000)⟩, ⟨areaIndex (0,8,9),true,(113699/1000000)⟩, ⟨areaIndex (0,1,7),true,(100233/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(12631/125000)⟩, ⟨areaIndex (3,5,8),true,(51647/500000)⟩, ⟨areaIndex (4,5,9),true,(93731/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(48213/500000)⟩, ⟨areaIndex (3,5,7),true,(110489/1000000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩,
   ⟨areaIndex (2,8,9),false,(144863/200000)⟩, ⟨areaIndex (2,5,7),false,(144863/200000)⟩, ⟨areaIndex (2,3,8),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[28, 45, 25, 47, 3, 46, 11],⟨areaIndex (5,7,9),true,(105963/1000000)⟩⟩, .regular ⟨.polynomial 13,[56, 41, 33, 9, 55, 43, 15],⟨areaIndex (1,7,9),true,(103891/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 60, 53, 47, 57, 42, 20],⟨areaIndex (2,7,9),true,(50883/500000)⟩⟩, .regular ⟨.polynomial 15,[74, 33, 59, 66, 73, 39, 24],⟨areaIndex (1,4,8),true,(112823/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[72, 34, 51, 67, 10, 40, 25],⟨areaIndex (2,4,8),true,(22637/200000)⟩⟩, .regular ⟨.polynomial 17,[52, 30, 47, 36, 51, 8, 14],⟨areaIndex (3,5,7),true,(8619/62500)⟩⟩,
   .regular ⟨.polynomial 18,[8, 71, 61],⟨areaIndex (0,1,3),true,(286233/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 72, 53],⟨areaIndex (0,2,3),true,(74969/250000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 58, 38],⟨areaIndex (1,4,5),true,(298823/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 50, 39],⟨areaIndex (2,4,5),true,(59837/200000)⟩⟩,
   .regular ⟨.polynomial 22,[53, 7, 39],⟨areaIndex (2,4,9),true,(143883/500000)⟩⟩, .regular ⟨.polynomial 23,[75],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(143883/500000)⟩, ⟨areaIndex (2,4,5),true,(59837/200000)⟩,
   ⟨areaIndex (1,4,5),true,(298823/1000000)⟩, ⟨areaIndex (0,2,3),true,(74969/250000)⟩, ⟨areaIndex (0,1,3),true,(286233/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(8619/62500)⟩, ⟨areaIndex (2,4,8),true,(22637/200000)⟩, ⟨areaIndex (1,4,8),true,(112823/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(50883/500000)⟩, ⟨areaIndex (1,7,9),true,(103891/1000000)⟩, ⟨areaIndex (5,7,9),true,(105963/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 25,[61],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(140163/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[39, 70, 80, 17, 85, 33],⟨areaIndex (1,5,7),false,(754721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[40, 71, 81, 18, 80, 7, 54],⟨areaIndex (4,5,7),true,(137493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[37, 47, 78, 80, 10, 74, 73],⟨areaIndex (1,3,8),true,(41277/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[38, 48, 79, 81, 20, 71, 69],⟨areaIndex (1,7,8),true,(116439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[39, 49, 80, 82, 11, 67, 66],⟨areaIndex (2,3,8),true,(331871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[40, 50, 81, 83, 20, 63, 62],⟨areaIndex (2,7,8),true,(59047/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[41, 51, 82, 84, 86, 58, 15],⟨areaIndex (3,7,8),true,(49223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[41, 25, 23, 83, 94, 30, 80],⟨areaIndex (1,2,8),true,(23653/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[41, 17, 74, 78, 81, 68, 63],⟨areaIndex (2,7,9),true,(18681/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(18681/125000)⟩, ⟨areaIndex (1,2,8),true,(23653/250000)⟩, ⟨areaIndex (3,7,8),true,(49223/500000)⟩,
   ⟨areaIndex (2,7,8),true,(59047/500000)⟩, ⟨areaIndex (2,3,8),true,(331871/1000000)⟩, ⟨areaIndex (1,7,8),true,(116439/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(41277/125000)⟩, ⟨areaIndex (4,5,7),true,(137493/1000000)⟩, ⟨areaIndex (1,5,7),false,(754721/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(140163/200000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[42, 28, 74, 6, 82, 69, 64],⟨areaIndex (2,8,9),true,(36679/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[9, 53, 6, 75, 82, 63, 62],⟨areaIndex (3,4,8),true,(115919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[41, 51, 24, 7, 83, 0, 61],⟨areaIndex (3,4,7),true,(118739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[42, 52, 25, 8, 83, 31, 60],⟨areaIndex (3,5,7),true,(83753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[13, 1, 71, 74, 5, 10, 24],⟨areaIndex (1,7,8),true,(128293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 1, 71, 75, 101, 22, 99],⟨areaIndex (0,1,7),true,(152439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[17, 2, 72, 76, 22, 18],⟨areaIndex (0,2,7),true,(120851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[18, 3, 73, 77, 18],⟨areaIndex (2,5,7),false,(323247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[19, 36, 73, 12, 24, 20],⟨areaIndex (0,2,8),true,(66417/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[46, 62, 9, 76, 0, 96, 34],⟨areaIndex (0,7,8),true,(49891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 62, 13, 75, 82, 72, 7],⟨areaIndex (3,4,8),true,(123459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 63, 14, 76, 82, 7],⟨areaIndex (3,5,8),true,(12393/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(12393/100000)⟩, ⟨areaIndex (3,4,8),true,(123459/1000000)⟩, ⟨areaIndex (0,7,8),true,(49891/500000)⟩,
   ⟨areaIndex (0,2,8),true,(66417/500000)⟩, ⟨areaIndex (2,5,7),false,(323247/500000)⟩, ⟨areaIndex (0,2,7),true,(120851/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(152439/1000000)⟩, ⟨areaIndex (1,7,8),true,(128293/1000000)⟩, ⟨areaIndex (3,5,7),true,(83753/500000)⟩,
   ⟨areaIndex (3,4,7),true,(118739/1000000)⟩, ⟨areaIndex (3,4,8),true,(115919/1000000)⟩, ⟨areaIndex (2,8,9),true,(36679/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[4, 64, 15, 77, 25, 41, 65],⟨areaIndex (4,8,9),true,(121151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[5, 65, 16, 78, 77, 36],⟨areaIndex (5,8,9),true,(28769/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[50, 0, 13, 79, 96, 54],⟨areaIndex (1,8,9),false,(147997/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[51, 1, 14, 80, 51],⟨areaIndex (2,8,9),false,(702239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 65, 16, 19, 88, 5, 75],⟨areaIndex (3,4,7),true,(62057/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 66, 17, 20, 88, 5, 74],⟨areaIndex (3,5,7),true,(89587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[2, 67, 18, 21, 82, 4],⟨areaIndex (5,7,9),true,(58199/500000)⟩⟩, .regular ⟨.polynomial 26,[21, 71],⟨areaIndex (1,3,5),true,(87287/125000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 72],⟨areaIndex (2,3,5),true,(87287/125000)⟩⟩, .regular ⟨.polynomial 28,[15, 110, 100],⟨areaIndex (0,1,3),true,(338439/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 111, 92],⟨areaIndex (0,2,3),true,(306851/1000000)⟩⟩, .regular ⟨.polynomial 30,[108, 13, 75],⟨areaIndex (0,5,7),true,(142891/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(142891/500000)⟩, ⟨areaIndex (0,2,3),true,(306851/1000000)⟩, ⟨areaIndex (0,1,3),true,(338439/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(87287/125000)⟩, ⟨areaIndex (1,3,5),true,(87287/125000)⟩, ⟨areaIndex (5,7,9),true,(58199/500000)⟩,
   ⟨areaIndex (3,5,7),true,(89587/500000)⟩, ⟨areaIndex (3,4,7),true,(62057/500000)⟩, ⟨areaIndex (2,8,9),false,(702239/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(147997/200000)⟩, ⟨areaIndex (5,8,9),true,(28769/250000)⟩, ⟨areaIndex (4,8,9),true,(121151/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 31,[109, 49, 10],⟨areaIndex (0,5,9),true,(12871/40000)⟩⟩, .regular ⟨.polynomial 32,[67, 104, 7],⟨areaIndex (1,5,7),false,(22437/31250)⟩⟩,
   .regular ⟨.polynomial 33,[100, 21, 78],⟨areaIndex (1,5,7),true,(314293/1000000)⟩⟩, .regular ⟨.polynomial 34,[97, 94, 10],⟨areaIndex (2,3,4),true,(155057/500000)⟩⟩,
   .regular ⟨.polynomial 35,[39, 98, 10],⟨areaIndex (2,5,7),false,(317413/500000)⟩⟩, .regular ⟨.polynomial 0,[40, 94, 17],⟨areaIndex (2,3,8),false,(69007/100000)⟩⟩,
   .regular ⟨.polynomial 36,[95, 33, 82],⟨areaIndex (2,5,7),true,(152047/500000)⟩⟩, .regular ⟨.polynomial 37,[34, 31, 80],⟨areaIndex (2,8,9),true,(180271/500000)⟩⟩,
   .regular ⟨.polynomial 3,[128, 96, 44, 114, 78],⟨areaIndex (1,2,5),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 47, 45, 5, 44],⟨areaIndex (0,2,4),true,(196611/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 93, 103, 96, 43],⟨areaIndex (3,5,9),true,(105007/1000000)⟩⟩, .regular ⟨.polynomial 40,[1, 97, 123, 7, 45],⟨areaIndex (0,3,4),true,(72681/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(72681/500000)⟩, ⟨areaIndex (3,5,9),true,(105007/1000000)⟩, ⟨areaIndex (0,2,4),true,(196611/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(130387/1000000)⟩, ⟨areaIndex (2,8,9),true,(180271/500000)⟩, ⟨areaIndex (2,5,7),true,(152047/500000)⟩,
   ⟨areaIndex (2,3,8),false,(69007/100000)⟩, ⟨areaIndex (2,5,7),false,(317413/500000)⟩, ⟨areaIndex (2,3,4),true,(155057/500000)⟩,
   ⟨areaIndex (1,5,7),true,(314293/1000000)⟩, ⟨areaIndex (1,5,7),false,(22437/31250)⟩, ⟨areaIndex (0,5,9),true,(12871/40000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 6,[50, 1, 100, 98, 47],⟨areaIndex (4,5,9),true,(105797/1000000)⟩⟩, .regular ⟨.polynomial 7,[16, 89, 102, 19, 8],⟨areaIndex (3,5,8),true,(64273/500000)⟩⟩,
   .regular ⟨.polynomial 8,[103, 19, 102, 90, 9],⟨areaIndex (5,8,9),true,(371/3125)⟩⟩, .regular ⟨.polynomial 11,[51, 118, 8, 17, 15, 122, 81],⟨areaIndex (0,2,7),true,(156987/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[52, 46, 105, 18, 125, 123, 82],⟨areaIndex (0,2,8),true,(2087/15625)⟩⟩, .regular ⟨.polynomial 42,[129, 110, 4, 18, 16, 13, 52],⟨areaIndex (0,4,9),true,(87209/500000)⟩⟩,
   .regular ⟨.polynomial 12,[94, 111, 91, 21, 3, 112, 12],⟨areaIndex (5,7,9),true,(122641/1000000)⟩⟩, .regular ⟨.polynomial 43,[21, 12, 122, 55, 132, 10, 54],⟨areaIndex (0,1,7),true,(77723/500000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 109, 33, 56, 131, 23, 54],⟨areaIndex (0,3,8),true,(31319/200000)⟩⟩, .regular ⟨.polynomial 45,[132, 109, 32, 57, 3, 110, 55],⟨areaIndex (0,8,9),true,(31779/200000)⟩⟩,
   .regular ⟨.polynomial 13,[125, 110, 102, 13, 124, 15, 57],⟨areaIndex (1,7,9),true,(115709/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 103, 111, 126, 129, 29, 87],⟨areaIndex (2,3,7),true,(47887/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(47887/500000)⟩, ⟨areaIndex (1,7,9),true,(115709/1000000)⟩, ⟨areaIndex (0,8,9),true,(31779/200000)⟩,
   ⟨areaIndex (0,3,8),true,(31319/200000)⟩, ⟨areaIndex (0,1,7),true,(77723/500000)⟩, ⟨areaIndex (5,7,9),true,(122641/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(87209/500000)⟩, ⟨areaIndex (0,2,8),true,(2087/15625)⟩, ⟨areaIndex (0,2,7),true,(156987/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(371/3125)⟩, ⟨areaIndex (3,5,8),true,(64273/500000)⟩, ⟨areaIndex (4,5,9),true,(105797/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 47,[131, 55, 28, 115, 15, 31, 59],⟨areaIndex (1,4,7),true,(5177/50000)⟩⟩, .regular ⟨.polynomial 15,[27, 103, 29, 136, 143, 38, 94],⟨areaIndex (1,4,8),true,(15349/125000)⟩⟩,
   .regular ⟨.polynomial 16,[27, 104, 29, 137, 62, 39, 95],⟨areaIndex (2,4,8),true,(72791/500000)⟩⟩, .regular ⟨.polynomial 18,[7, 140, 130],⟨areaIndex (0,1,3),true,(170723/500000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 141, 4],⟨areaIndex (0,2,3),true,(345761/1000000)⟩⟩, .regular ⟨.polynomial 48,[132, 4, 36],⟨areaIndex (1,3,4),true,(160327/500000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 128, 108],⟨areaIndex (1,4,5),true,(38599/125000)⟩⟩, .regular ⟨.polynomial 49,[7, 122, 38],⟨areaIndex (2,3,4),true,(39111/125000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 121, 110],⟨areaIndex (2,4,5),true,(165791/500000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,5),false,(85889/125000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,3,4),false,(334209/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[107, 138, 148, 15, 147, 4, 121],⟨areaIndex (4,5,7),true,(1109/8000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(1109/8000)⟩, ⟨areaIndex (2,3,4),false,(334209/500000)⟩, ⟨areaIndex (2,4,5),false,(85889/125000)⟩,
   ⟨areaIndex (2,4,5),true,(165791/500000)⟩, ⟨areaIndex (2,3,4),true,(39111/125000)⟩, ⟨areaIndex (1,4,5),true,(38599/125000)⟩,
   ⟨areaIndex (1,3,4),true,(160327/500000)⟩, ⟨areaIndex (0,2,3),true,(345761/1000000)⟩, ⟨areaIndex (0,1,3),true,(170723/500000)⟩,
   ⟨areaIndex (2,4,8),true,(72791/500000)⟩, ⟨areaIndex (1,4,8),true,(15349/125000)⟩, ⟨areaIndex (1,4,7),true,(5177/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[104, 114, 145, 147, 8, 6, 40],⟨areaIndex (1,3,8),true,(46123/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[105, 115, 146, 148, 17, 12, 34],⟨areaIndex (1,7,8),true,(677/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[106, 116, 147, 149, 9, 6, 41],⟨areaIndex (2,3,8),true,(2909/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[107, 117, 148, 150, 23, 130, 32],⟨areaIndex (2,7,8),true,(126367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[108, 118, 149, 151, 153, 47, 46],⟨areaIndex (3,7,8),true,(107227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[108, 26, 19, 150, 161, 32, 147],⟨areaIndex (1,2,8),true,(1247/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[40, 118, 4, 140, 12, 128, 49],⟨areaIndex (3,4,8),true,(63259/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[52, 116, 20, 5, 13, 0, 126],⟨areaIndex (3,4,7),true,(31713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[53, 117, 21, 6, 48, 30, 33],⟨areaIndex (3,5,7),true,(183251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[10, 1, 136, 21, 28, 24, 156],⟨areaIndex (0,7,8),true,(109547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 2, 137, 22, 4, 9, 20],⟨areaIndex (1,7,8),true,(70259/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[82, 2, 40, 23, 167, 19, 165],⟨areaIndex (0,1,7),true,(176297/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(176297/1000000)⟩, ⟨areaIndex (1,7,8),true,(70259/500000)⟩, ⟨areaIndex (0,7,8),true,(109547/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(183251/1000000)⟩, ⟨areaIndex (3,4,7),true,(31713/250000)⟩, ⟨areaIndex (3,4,8),true,(63259/500000)⟩,
   ⟨areaIndex (1,2,8),true,(1247/12500)⟩, ⟨areaIndex (3,7,8),true,(107227/1000000)⟩, ⟨areaIndex (2,7,8),true,(126367/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(2909/8000)⟩, ⟨areaIndex (1,7,8),true,(677/5000)⟩, ⟨areaIndex (1,3,8),true,(46123/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[83, 3, 41, 24, 83],⟨areaIndex (2,5,7),false,(25119/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[84, 35, 138, 10, 20, 85],⟨areaIndex (0,2,8),true,(73653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 126, 10, 139, 18, 136, 6],⟨areaIndex (3,4,8),true,(130577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 127, 11, 140, 54, 6],⟨areaIndex (3,5,8),true,(16319/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 128, 12, 141, 140, 33],⟨areaIndex (5,8,9),true,(6047/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[113, 0, 45, 142, 159, 117],⟨areaIndex (1,8,9),false,(733109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[114, 1, 46, 143, 114],⟨areaIndex (2,8,9),false,(5571/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 128, 79, 15, 23, 4, 138],⟨areaIndex (3,4,7),true,(13043/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 129, 80, 16, 59, 4, 45],⟨areaIndex (3,5,7),true,(94861/500000)⟩⟩, .regular ⟨.polynomial 26,[16, 133],⟨areaIndex (1,3,5),true,(707077/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 134],⟨areaIndex (2,3,5),true,(707077/1000000)⟩⟩, .regular ⟨.polynomial 28,[11, 172, 162],⟨areaIndex (0,1,3),true,(362297/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(362297/1000000)⟩, ⟨areaIndex (2,3,5),true,(707077/1000000)⟩, ⟨areaIndex (1,3,5),true,(707077/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(94861/500000)⟩, ⟨areaIndex (3,4,7),true,(13043/100000)⟩, ⟨areaIndex (2,8,9),false,(5571/8000)⟩,
   ⟨areaIndex (1,8,9),false,(733109/1000000)⟩, ⟨areaIndex (5,8,9),true,(6047/50000)⟩, ⟨areaIndex (3,5,8),true,(16319/125000)⟩,
   ⟨areaIndex (3,4,8),true,(130577/1000000)⟩, ⟨areaIndex (0,2,8),true,(73653/500000)⟩, ⟨areaIndex (2,5,7),false,(25119/40000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 50,[39, 169, 8],⟨areaIndex (0,3,5),true,(380147/1000000)⟩⟩, .regular ⟨.polynomial 30,[170, 15, 137],⟨areaIndex (0,5,7),true,(295547/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[160, 15, 138],⟨areaIndex (1,5,7),true,(163259/500000)⟩⟩, .regular ⟨.polynomial 34,[39, 154, 7],⟨areaIndex (2,3,4),true,(79801/250000)⟩⟩,
   .regular ⟨.polynomial 35,[99, 40, 7],⟨areaIndex (2,5,7),false,(9711/15625)⟩⟩, .regular ⟨.polynomial 0,[100, 154, 13],⟨areaIndex (2,3,8),false,(85431/125000)⟩⟩,
   .regular ⟨.polynomial 36,[155, 26, 142],⟨areaIndex (2,5,7),true,(312367/1000000)⟩⟩, .regular ⟨.polynomial 37,[27, 91, 140],⟨areaIndex (2,8,9),true,(73763/200000)⟩⟩,
   .regular ⟨.polynomial 51,[39, 154, 7, 4, 103],⟨areaIndex (0,3,4),true,(169239/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 152, 162, 155, 34],⟨areaIndex (3,5,9),true,(55659/500000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 146, 159, 13, 5],⟨areaIndex (3,5,8),true,(67097/500000)⟩⟩, .regular ⟨.polynomial 8,[160, 52, 159, 147, 6],⟨areaIndex (5,8,9),true,(122199/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(122199/1000000)⟩, ⟨areaIndex (3,5,8),true,(67097/500000)⟩, ⟨areaIndex (3,5,9),true,(55659/500000)⟩,
   ⟨areaIndex (0,3,4),true,(169239/1000000)⟩, ⟨areaIndex (2,8,9),true,(73763/200000)⟩, ⟨areaIndex (2,5,7),true,(312367/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(85431/125000)⟩, ⟨areaIndex (2,5,7),false,(9711/15625)⟩, ⟨areaIndex (2,3,4),true,(79801/250000)⟩,
   ⟨areaIndex (1,5,7),true,(163259/500000)⟩, ⟨areaIndex (0,5,7),true,(295547/1000000)⟩, ⟨areaIndex (0,3,5),true,(380147/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 11,[108, 175, 5, 12, 10, 179, 138],⟨areaIndex (0,2,7),true,(84129/500000)⟩⟩, .regular ⟨.polynomial 12,[149, 166, 146, 14, 1, 49, 7],⟨areaIndex (5,7,9),true,(62997/500000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 163, 23, 110, 185, 15, 40],⟨areaIndex (0,3,8),true,(171629/1000000)⟩⟩, .regular ⟨.polynomial 13,[178, 163, 155, 66, 177, 8, 110],⟨areaIndex (1,7,9),true,(58279/500000)⟩⟩,
   .regular ⟨.polynomial 46,[67, 156, 164, 179, 182, 19, 140],⟨areaIndex (2,3,7),true,(96781/1000000)⟩⟩, .regular ⟨.polynomial 47,[184, 41, 19, 168, 68, 21, 112],⟨areaIndex (1,4,7),true,(13183/125000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 156, 19, 189, 114, 27, 147],⟨areaIndex (2,4,8),true,(15289/100000)⟩⟩, .regular ⟨.polynomial 19,[6, 192, 2],⟨areaIndex (0,2,3),true,(358039/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 171, 24],⟨areaIndex (2,3,4),true,(320211/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 170, 159],⟨areaIndex (2,4,5),true,(33889/100000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,5),false,(679789/1000000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,3,4),false,(66111/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(66111/100000)⟩, ⟨areaIndex (2,4,5),false,(679789/1000000)⟩, ⟨areaIndex (2,4,5),true,(33889/100000)⟩,
   ⟨areaIndex (2,3,4),true,(320211/1000000)⟩, ⟨areaIndex (0,2,3),true,(358039/1000000)⟩, ⟨areaIndex (2,4,8),true,(15289/100000)⟩,
   ⟨areaIndex (1,4,7),true,(13183/125000)⟩, ⟨areaIndex (2,3,7),true,(96781/1000000)⟩, ⟨areaIndex (1,7,9),true,(58279/500000)⟩,
   ⟨areaIndex (0,3,8),true,(171629/1000000)⟩, ⟨areaIndex (5,7,9),true,(62997/500000)⟩, ⟨areaIndex (0,2,7),true,(84129/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[152, 162, 193, 195, 36, 6, 21],⟨areaIndex (1,7,8),true,(140869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[153, 163, 194, 196, 5, 4, 26],⟨areaIndex (2,3,8),true,(185863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[154, 164, 195, 197, 13, 177, 19],⟨areaIndex (2,7,8),true,(64369/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[155, 165, 196, 198, 200, 31, 30],⟨areaIndex (3,7,8),true,(13659/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[34, 161, 12, 3, 30, 17, 18],⟨areaIndex (3,5,7),true,(190531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[5, 33, 180, 12, 39, 14, 200],⟨areaIndex (0,7,8),true,(57387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[125, 1, 23, 13, 210, 30, 208],⟨areaIndex (0,1,7),true,(11609/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[126, 2, 24, 14, 126],⟨areaIndex (2,5,7),false,(77461/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[127, 21, 181, 6, 12, 128],⟨areaIndex (0,2,8),true,(151057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 169, 6, 182, 12, 179, 37],⟨areaIndex (3,4,8),true,(33179/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 170, 7, 183, 35, 5],⟨areaIndex (3,5,8),true,(33677/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 171, 8, 184, 183, 21],⟨areaIndex (5,8,9),true,(123061/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(123061/1000000)⟩, ⟨areaIndex (3,5,8),true,(33677/250000)⟩, ⟨areaIndex (3,4,8),true,(33179/250000)⟩,
   ⟨areaIndex (0,2,8),true,(151057/1000000)⟩, ⟨areaIndex (2,5,7),false,(77461/125000)⟩, ⟨areaIndex (0,1,7),true,(11609/62500)⟩,
   ⟨areaIndex (0,7,8),true,(57387/500000)⟩, ⟨areaIndex (3,5,7),true,(190531/1000000)⟩, ⟨areaIndex (3,7,8),true,(13659/125000)⟩,
   ⟨areaIndex (2,7,8),true,(64369/500000)⟩, ⟨areaIndex (2,3,8),true,(185863/500000)⟩, ⟨areaIndex (1,7,8),true,(140869/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[156, 0, 28, 185, 156],⟨areaIndex (2,8,9),false,(347127/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 170, 121, 10, 16, 3, 180],⟨areaIndex (3,4,7),true,(26397/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 171, 122, 11, 39, 3, 28],⟨areaIndex (3,5,7),true,(98079/500000)⟩⟩, .regular ⟨.polynomial 27,[11, 175],⟨areaIndex (2,3,5),true,(354561/500000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 213, 203],⟨areaIndex (0,1,3),true,(11617/31250)⟩⟩, .regular ⟨.polynomial 50,[26, 210, 6],⟨areaIndex (0,3,5),true,(399337/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[211, 12, 178],⟨areaIndex (0,5,7),true,(150387/500000)⟩⟩, .regular ⟨.polynomial 34,[26, 194, 5],⟨areaIndex (2,3,4),true,(160883/500000)⟩⟩,
   .regular ⟨.polynomial 35,[139, 27, 5],⟨areaIndex (2,5,7),false,(614061/1000000)⟩⟩, .regular ⟨.polynomial 0,[140, 194, 10],⟨areaIndex (2,3,8),false,(169823/250000)⟩⟩,
   .regular ⟨.polynomial 36,[195, 19, 182],⟨areaIndex (2,5,7),true,(157369/500000)⟩⟩, .regular ⟨.polynomial 37,[20, 131, 180],⟨areaIndex (2,8,9),true,(185593/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(185593/500000)⟩, ⟨areaIndex (2,5,7),true,(157369/500000)⟩, ⟨areaIndex (2,3,8),false,(169823/250000)⟩,
   ⟨areaIndex (2,5,7),false,(614061/1000000)⟩, ⟨areaIndex (2,3,4),true,(160883/500000)⟩, ⟨areaIndex (0,5,7),true,(150387/500000)⟩,
   ⟨areaIndex (0,3,5),true,(399337/1000000)⟩, ⟨areaIndex (0,1,3),true,(11617/31250)⟩, ⟨areaIndex (2,3,5),true,(354561/500000)⟩,
   ⟨areaIndex (3,5,7),true,(98079/500000)⟩, ⟨areaIndex (3,4,7),true,(26397/200000)⟩, ⟨areaIndex (2,8,9),false,(347127/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 51,[28, 194, 6, 4, 143],⟨areaIndex (0,3,4),true,(8919/50000)⟩⟩, .regular ⟨.polynomial 39,[9, 192, 202, 195, 25],⟨areaIndex (3,5,9),true,(28209/250000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 186, 199, 11, 5],⟨areaIndex (3,5,8),true,(27421/200000)⟩⟩, .regular ⟨.polynomial 8,[200, 37, 199, 187, 6],⟨areaIndex (5,8,9),true,(31047/250000)⟩⟩,
   .regular ⟨.polynomial 11,[148, 215, 5, 11, 9, 219, 178],⟨areaIndex (0,2,7),true,(172619/1000000)⟩⟩, .regular ⟨.polynomial 12,[189, 206, 186, 13, 1, 36, 7],⟨areaIndex (5,7,9),true,(127509/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 203, 20, 150, 225, 14, 31],⟨areaIndex (0,3,8),true,(87943/500000)⟩⟩, .regular ⟨.polynomial 46,[106, 195, 203, 218, 221, 16, 179],⟨areaIndex (2,3,7),true,(19479/200000)⟩⟩,
   .regular ⟨.polynomial 16,[36, 194, 16, 227, 152, 22, 185],⟨areaIndex (2,4,8),true,(31017/200000)⟩⟩, .regular ⟨.polynomial 19,[4, 230, 1],⟨areaIndex (0,2,3),true,(181507/500000)⟩⟩,
   .regular ⟨.polynomial 49,[2, 209, 20],⟨areaIndex (2,3,4),true,(16119/50000)⟩⟩, .regular ⟨.polynomial 52,[154, 3, 20],⟨areaIndex (2,5,7),false,(613447/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(613447/1000000)⟩, ⟨areaIndex (2,3,4),true,(16119/50000)⟩, ⟨areaIndex (0,2,3),true,(181507/500000)⟩,
   ⟨areaIndex (2,4,8),true,(31017/200000)⟩, ⟨areaIndex (2,3,7),true,(19479/200000)⟩, ⟨areaIndex (0,3,8),true,(87943/500000)⟩,
   ⟨areaIndex (5,7,9),true,(127509/1000000)⟩, ⟨areaIndex (0,2,7),true,(172619/1000000)⟩, ⟨areaIndex (5,8,9),true,(31047/250000)⟩,
   ⟨areaIndex (3,5,8),true,(27421/200000)⟩, ⟨areaIndex (3,5,9),true,(28209/250000)⟩, ⟨areaIndex (0,3,4),true,(8919/50000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 21,[3, 209, 198],⟨areaIndex (2,4,5),true,(68217/200000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,5),false,(33881/50000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,3,4),false,(131783/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[191, 201, 232, 234, 5, 4, 23],⟨areaIndex (2,3,8),true,(18711/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[192, 202, 233, 235, 11, 215, 17],⟨areaIndex (2,7,8),true,(64777/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[193, 203, 234, 236, 238, 27, 26],⟨areaIndex (3,7,8),true,(110241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[3, 28, 217, 10, 33, 11, 237],⟨areaIndex (0,7,8),true,(116327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[162, 28, 20, 11, 247, 26, 245],⟨areaIndex (0,1,7),true,(94863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[163, 17, 217, 4, 10, 164],⟨areaIndex (0,2,8),true,(76167/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 205, 4, 218, 10, 215, 31],⟨areaIndex (3,4,8),true,(33421/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 206, 5, 219, 30, 31],⟨areaIndex (3,5,8),true,(68621/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 207, 6, 220, 219, 17],⟨areaIndex (5,8,9),true,(62271/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(62271/500000)⟩, ⟨areaIndex (3,5,8),true,(68621/500000)⟩, ⟨areaIndex (3,4,8),true,(33421/250000)⟩,
   ⟨areaIndex (0,2,8),true,(76167/500000)⟩, ⟨areaIndex (0,1,7),true,(94863/500000)⟩, ⟨areaIndex (0,7,8),true,(116327/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(110241/1000000)⟩, ⟨areaIndex (2,7,8),true,(64777/500000)⟩, ⟨areaIndex (2,3,8),true,(18711/50000)⟩,
   ⟨areaIndex (2,3,4),false,(131783/200000)⟩, ⟨areaIndex (2,4,5),false,(33881/50000)⟩, ⟨areaIndex (2,4,5),true,(68217/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[192, 0, 24, 221, 192],⟨areaIndex (2,8,9),false,(692773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 206, 157, 8, 14, 3, 216],⟨areaIndex (3,4,7),true,(132569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 207, 158, 9, 34, 3, 24],⟨areaIndex (3,5,7),true,(49537/250000)⟩⟩, .regular ⟨.polynomial 27,[9, 211],⟨areaIndex (2,3,5),true,(710091/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 249, 239],⟨areaIndex (0,1,3),true,(187863/500000)⟩⟩, .regular ⟨.polynomial 50,[22, 246, 6],⟨areaIndex (0,3,5),true,(25383/62500)⟩⟩,
   .regular ⟨.polynomial 30,[247, 11, 214],⟨areaIndex (0,5,7),true,(302327/1000000)⟩⟩, .regular ⟨.polynomial 34,[23, 230, 5],⟨areaIndex (2,3,4),true,(80741/250000)⟩⟩,
   .regular ⟨.polynomial 35,[175, 24, 5],⟨areaIndex (2,5,7),false,(611457/1000000)⟩⟩, .regular ⟨.polynomial 0,[176, 230, 10],⟨areaIndex (2,3,8),false,(338379/500000)⟩⟩,
   .regular ⟨.polynomial 36,[231, 17, 218],⟨areaIndex (2,5,7),true,(157777/500000)⟩⟩, .regular ⟨.polynomial 37,[18, 167, 216],⟨areaIndex (2,8,9),true,(186001/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(186001/500000)⟩, ⟨areaIndex (2,5,7),true,(157777/500000)⟩, ⟨areaIndex (2,3,8),false,(338379/500000)⟩,
   ⟨areaIndex (2,5,7),false,(611457/1000000)⟩, ⟨areaIndex (2,3,4),true,(80741/250000)⟩, ⟨areaIndex (0,5,7),true,(302327/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(25383/62500)⟩, ⟨areaIndex (0,1,3),true,(187863/500000)⟩, ⟨areaIndex (2,3,5),true,(710091/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(49537/250000)⟩, ⟨areaIndex (3,4,7),true,(132569/1000000)⟩, ⟨areaIndex (2,8,9),false,(692773/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 51,[26, 230, 6, 4, 179],⟨areaIndex (0,3,4),true,(36367/200000)⟩⟩, .regular ⟨.polynomial 39,[9, 228, 238, 231, 22],⟨areaIndex (3,5,9),true,(113349/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 222, 235, 11, 5],⟨areaIndex (3,5,8),true,(138139/1000000)⟩⟩, .regular ⟨.polynomial 8,[236, 33, 235, 223, 6],⟨areaIndex (5,8,9),true,(31237/250000)⟩⟩,
   .regular ⟨.polynomial 11,[184, 251, 5, 11, 9, 255, 214],⟨areaIndex (0,2,7),true,(174341/1000000)⟩⟩, .regular ⟨.polynomial 12,[225, 242, 222, 13, 1, 33, 7],⟨areaIndex (5,7,9),true,(64171/500000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 239, 20, 186, 261, 14, 28],⟨areaIndex (0,3,8),true,(88727/500000)⟩⟩, .regular ⟨.polynomial 46,[142, 231, 239, 254, 257, 16, 215],⟨areaIndex (2,3,7),true,(19517/200000)⟩⟩,
   .regular ⟨.polynomial 16,[34, 230, 16, 263, 188, 22, 221],⟨areaIndex (2,4,8),true,(156021/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 266, 1],⟨areaIndex (0,2,3),true,(182463/500000)⟩⟩,
   .regular ⟨.polynomial 49,[2, 245, 20],⟨areaIndex (2,3,4),true,(161577/500000)⟩⟩, .regular ⟨.polynomial 52,[190, 3, 20],⟨areaIndex (2,5,7),false,(611267/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(611267/1000000)⟩, ⟨areaIndex (2,3,4),true,(161577/500000)⟩, ⟨areaIndex (0,2,3),true,(182463/500000)⟩,
   ⟨areaIndex (2,4,8),true,(156021/1000000)⟩, ⟨areaIndex (2,3,7),true,(19517/200000)⟩, ⟨areaIndex (0,3,8),true,(88727/500000)⟩,
   ⟨areaIndex (5,7,9),true,(64171/500000)⟩, ⟨areaIndex (0,2,7),true,(174341/1000000)⟩, ⟨areaIndex (5,8,9),true,(31237/250000)⟩,
   ⟨areaIndex (3,5,8),true,(138139/1000000)⟩, ⟨areaIndex (3,5,9),true,(113349/1000000)⟩, ⟨areaIndex (0,3,4),true,(36367/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[3, 245, 234],⟨areaIndex (2,4,5),true,(342021/1000000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,5),false,(338423/500000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,3,4),false,(657979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[227, 237, 268, 270, 5, 4, 23],⟨areaIndex (2,3,8),true,(93789/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[228, 238, 269, 271, 11, 251, 17],⟨areaIndex (2,7,8),true,(64931/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[229, 239, 270, 272, 274, 27, 26],⟨areaIndex (3,7,8),true,(55277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[3, 28, 253, 10, 33, 11, 273],⟨areaIndex (0,7,8),true,(116891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[198, 28, 20, 11, 283, 26, 281],⟨areaIndex (0,1,7),true,(191363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[199, 17, 253, 4, 10, 200],⟨areaIndex (0,2,8),true,(76409/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 241, 4, 254, 10, 251, 31],⟨areaIndex (3,4,8),true,(33509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 242, 5, 255, 30, 31],⟨areaIndex (3,5,8),true,(69091/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 243, 6, 256, 255, 17],⟨areaIndex (5,8,9),true,(125113/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(125113/1000000)⟩, ⟨areaIndex (3,5,8),true,(69091/500000)⟩, ⟨areaIndex (3,4,8),true,(33509/250000)⟩,
   ⟨areaIndex (0,2,8),true,(76409/500000)⟩, ⟨areaIndex (0,1,7),true,(191363/1000000)⟩, ⟨areaIndex (0,7,8),true,(116891/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(55277/500000)⟩, ⟨areaIndex (2,7,8),true,(64931/500000)⟩, ⟨areaIndex (2,3,8),true,(93789/250000)⟩,
   ⟨areaIndex (2,3,4),false,(657979/1000000)⟩, ⟨areaIndex (2,4,5),false,(338423/500000)⟩, ⟨areaIndex (2,4,5),true,(342021/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[228, 0, 24, 257, 228],⟨areaIndex (2,8,9),false,(346101/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 242, 193, 8, 14, 3, 252],⟨areaIndex (3,4,7),true,(132781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 243, 194, 9, 34, 3, 24],⟨areaIndex (3,5,7),true,(39777/200000)⟩⟩, .regular ⟨.polynomial 27,[9, 247],⟨areaIndex (2,3,5),true,(177601/250000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 285, 275],⟨areaIndex (0,1,3),true,(377363/1000000)⟩⟩, .regular ⟨.polynomial 50,[22, 282, 6],⟨areaIndex (0,3,5),true,(102159/250000)⟩⟩,
   .regular ⟨.polynomial 30,[283, 11, 250],⟨areaIndex (0,5,7),true,(302891/1000000)⟩⟩, .regular ⟨.polynomial 34,[23, 266, 5],⟨areaIndex (2,3,4),true,(161683/500000)⟩⟩,
   .regular ⟨.polynomial 35,[211, 24, 5],⟨areaIndex (2,5,7),false,(61053/100000)⟩⟩, .regular ⟨.polynomial 0,[212, 266, 10],⟨areaIndex (2,3,8),false,(337909/500000)⟩⟩,
   .regular ⟨.polynomial 36,[267, 17, 254],⟨areaIndex (2,5,7),true,(157931/500000)⟩⟩, .regular ⟨.polynomial 37,[18, 203, 252],⟨areaIndex (2,8,9),true,(37231/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(37231/100000)⟩, ⟨areaIndex (2,5,7),true,(157931/500000)⟩, ⟨areaIndex (2,3,8),false,(337909/500000)⟩,
   ⟨areaIndex (2,5,7),false,(61053/100000)⟩, ⟨areaIndex (2,3,4),true,(161683/500000)⟩, ⟨areaIndex (0,5,7),true,(302891/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(102159/250000)⟩, ⟨areaIndex (0,1,3),true,(377363/1000000)⟩, ⟨areaIndex (2,3,5),true,(177601/250000)⟩,
   ⟨areaIndex (3,5,7),true,(39777/200000)⟩, ⟨areaIndex (3,4,7),true,(132781/1000000)⟩, ⟨areaIndex (2,8,9),false,(346101/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 51,[26, 266, 6, 4, 215],⟨areaIndex (0,3,4),true,(36621/200000)⟩⟩, .regular ⟨.polynomial 39,[9, 264, 274, 267, 22],⟨areaIndex (3,5,9),true,(56777/500000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 258, 271, 11, 5],⟨areaIndex (3,5,8),true,(34627/250000)⟩⟩, .regular ⟨.polynomial 8,[272, 33, 271, 259, 6],⟨areaIndex (5,8,9),true,(7829/62500)⟩⟩,
   .regular ⟨.polynomial 11,[220, 287, 5, 11, 9, 291, 250],⟨areaIndex (0,2,7),true,(175033/1000000)⟩⟩, .regular ⟨.polynomial 12,[261, 278, 258, 13, 1, 33, 7],⟨areaIndex (5,7,9),true,(32161/250000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 275, 20, 222, 297, 14, 28],⟨areaIndex (0,3,8),true,(8901/50000)⟩⟩, .regular ⟨.polynomial 46,[178, 267, 275, 290, 293, 16, 251],⟨areaIndex (2,3,7),true,(12207/125000)⟩⟩,
   .regular ⟨.polynomial 16,[34, 266, 16, 299, 224, 22, 257],⟨areaIndex (2,4,8),true,(156369/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 302, 1],⟨areaIndex (0,2,3),true,(365689/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[2, 281, 20],⟨areaIndex (2,3,4),true,(323437/1000000)⟩⟩, .regular ⟨.polynomial 52,[226, 3, 20],⟨areaIndex (2,5,7),false,(610459/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(610459/1000000)⟩, ⟨areaIndex (2,3,4),true,(323437/1000000)⟩, ⟨areaIndex (0,2,3),true,(365689/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(156369/1000000)⟩, ⟨areaIndex (2,3,7),true,(12207/125000)⟩, ⟨areaIndex (0,3,8),true,(8901/50000)⟩,
   ⟨areaIndex (5,7,9),true,(32161/250000)⟩, ⟨areaIndex (0,2,7),true,(175033/1000000)⟩, ⟨areaIndex (5,8,9),true,(7829/62500)⟩,
   ⟨areaIndex (3,5,8),true,(34627/250000)⟩, ⟨areaIndex (3,5,9),true,(56777/500000)⟩, ⟨areaIndex (0,3,4),true,(36621/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 21,[3, 281, 270],⟨areaIndex (2,4,5),true,(342369/1000000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,5),false,(676563/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,3,4),false,(657631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[263, 273, 304, 306, 5, 4, 23],⟨areaIndex (2,3,8),true,(375501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[264, 274, 305, 307, 11, 287, 17],⟨areaIndex (2,7,8),true,(129983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[265, 275, 306, 308, 310, 27, 26],⟨areaIndex (3,7,8),true,(110669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[3, 28, 289, 10, 33, 11, 309],⟨areaIndex (0,7,8),true,(1171/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[234, 28, 20, 11, 319, 26, 317],⟨areaIndex (0,1,7),true,(192029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[235, 17, 289, 4, 10, 236],⟨areaIndex (0,2,8),true,(153003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 277, 4, 290, 10, 287, 31],⟨areaIndex (3,4,8),true,(67083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 278, 5, 291, 30, 31],⟨areaIndex (3,5,8),true,(5541/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 279, 6, 292, 291, 17],⟨areaIndex (5,8,9),true,(5013/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(5013/40000)⟩, ⟨areaIndex (3,5,8),true,(5541/40000)⟩, ⟨areaIndex (3,4,8),true,(67083/500000)⟩,
   ⟨areaIndex (0,2,8),true,(153003/1000000)⟩, ⟨areaIndex (0,1,7),true,(192029/1000000)⟩, ⟨areaIndex (0,7,8),true,(1171/10000)⟩,
   ⟨areaIndex (3,7,8),true,(110669/1000000)⟩, ⟨areaIndex (2,7,8),true,(129983/1000000)⟩, ⟨areaIndex (2,3,8),true,(375501/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(657631/1000000)⟩, ⟨areaIndex (2,4,5),false,(676563/1000000)⟩, ⟨areaIndex (2,4,5),true,(342369/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[264, 0, 24, 293, 264],⟨areaIndex (2,8,9),false,(69199/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 278, 229, 8, 14, 3, 288],⟨areaIndex (3,4,7),true,(6643/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 279, 230, 9, 34, 3, 24],⟨areaIndex (3,5,7),true,(4979/25000)⟩⟩, .regular ⟨.polynomial 27,[9, 283],⟨areaIndex (2,3,5),true,(710519/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 321, 311],⟨areaIndex (0,1,3),true,(378029/1000000)⟩⟩, .regular ⟨.polynomial 50,[22, 318, 6],⟨areaIndex (0,3,5),true,(81909/200000)⟩⟩,
   .regular ⟨.polynomial 30,[319, 11, 286],⟨areaIndex (0,5,7),true,(3031/10000)⟩⟩, .regular ⟨.polynomial 34,[23, 302, 5],⟨areaIndex (2,3,4),true,(80879/250000)⟩⟩,
   .regular ⟨.polynomial 35,[247, 24, 5],⟨areaIndex (2,5,7),false,(76273/125000)⟩⟩, .regular ⟨.polynomial 0,[248, 302, 10],⟨areaIndex (2,3,8),false,(27019/40000)⟩⟩,
   .regular ⟨.polynomial 36,[303, 17, 290],⟨areaIndex (2,5,7),true,(315983/1000000)⟩⟩, .regular ⟨.polynomial 37,[18, 239, 288],⟨areaIndex (2,8,9),true,(372431/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(372431/1000000)⟩, ⟨areaIndex (2,5,7),true,(315983/1000000)⟩, ⟨areaIndex (2,3,8),false,(27019/40000)⟩,
   ⟨areaIndex (2,5,7),false,(76273/125000)⟩, ⟨areaIndex (2,3,4),true,(80879/250000)⟩, ⟨areaIndex (0,5,7),true,(3031/10000)⟩,
   ⟨areaIndex (0,3,5),true,(81909/200000)⟩, ⟨areaIndex (0,1,3),true,(378029/1000000)⟩, ⟨areaIndex (2,3,5),true,(710519/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(4979/25000)⟩, ⟨areaIndex (3,4,7),true,(6643/50000)⟩, ⟨areaIndex (2,8,9),false,(69199/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 51,[26, 302, 6, 4, 251],⟨areaIndex (0,3,4),true,(22947/125000)⟩⟩, .regular ⟨.polynomial 39,[9, 300, 310, 303, 22],⟨areaIndex (3,5,9),true,(11363/100000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 294, 307, 11, 5],⟨areaIndex (3,5,8),true,(69323/500000)⟩⟩, .regular ⟨.polynomial 8,[308, 33, 307, 295, 6],⟨areaIndex (5,8,9),true,(125381/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[256, 323, 5, 11, 9, 327, 286],⟨areaIndex (0,2,7),true,(175311/1000000)⟩⟩, .regular ⟨.polynomial 12,[297, 314, 294, 13, 1, 33, 7],⟨areaIndex (5,7,9),true,(32189/250000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 311, 20, 258, 333, 14, 28],⟨areaIndex (0,3,8),true,(178229/1000000)⟩⟩, .regular ⟨.polynomial 46,[214, 303, 311, 326, 329, 16, 287],⟨areaIndex (2,3,7),true,(48841/500000)⟩⟩,
   .regular ⟨.polynomial 16,[34, 302, 16, 335, 260, 22, 293],⟨areaIndex (2,4,8),true,(156503/1000000)⟩⟩, .regular ⟨.polynomial 53,[13, 3, 311, 249, 32, 305, 260],⟨areaIndex (4,7,9),true,(48177/500000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 339, 2],⟨areaIndex (0,2,3),true,(365993/1000000)⟩⟩, .regular ⟨.polynomial 49,[3, 318, 21],⟨areaIndex (2,3,4),true,(161771/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(161771/500000)⟩, ⟨areaIndex (0,2,3),true,(365993/1000000)⟩, ⟨areaIndex (4,7,9),true,(48177/500000)⟩,
   ⟨areaIndex (2,4,8),true,(156503/1000000)⟩, ⟨areaIndex (2,3,7),true,(48841/500000)⟩, ⟨areaIndex (0,3,8),true,(178229/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(32189/250000)⟩, ⟨areaIndex (0,2,7),true,(175311/1000000)⟩, ⟨areaIndex (5,8,9),true,(125381/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(69323/500000)⟩, ⟨areaIndex (3,5,9),true,(11363/100000)⟩, ⟨areaIndex (0,3,4),true,(22947/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 52,[263, 4, 21],⟨areaIndex (2,5,7),false,(305079/500000)⟩⟩, .regular ⟨.polynomial 21,[4, 318, 307],⟨areaIndex (2,4,5),true,(342503/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[321, 254, 4],⟨areaIndex (2,4,9),true,(169401/500000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(338229/500000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(657497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[301, 311, 342, 344, 6, 5, 25],⟨areaIndex (2,3,8),true,(375631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[302, 312, 343, 345, 13, 325, 19],⟨areaIndex (2,7,8),true,(8127/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[303, 313, 344, 346, 348, 29, 28],⟨areaIndex (3,7,8),true,(13839/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[3, 30, 327, 12, 35, 13, 347],⟨areaIndex (0,7,8),true,(5859/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[272, 30, 22, 13, 357, 28, 355],⟨areaIndex (0,1,7),true,(192299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[273, 19, 327, 4, 11, 274],⟨areaIndex (0,2,8),true,(76537/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 315, 4, 328, 11, 325, 33],⟨areaIndex (3,4,8),true,(67107/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(67107/500000)⟩, ⟨areaIndex (0,2,8),true,(76537/500000)⟩, ⟨areaIndex (0,1,7),true,(192299/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(5859/50000)⟩, ⟨areaIndex (3,7,8),true,(13839/125000)⟩, ⟨areaIndex (2,7,8),true,(8127/62500)⟩,
   ⟨areaIndex (2,3,8),true,(375631/1000000)⟩, ⟨areaIndex (2,3,4),false,(657497/1000000)⟩, ⟨areaIndex (2,4,5),false,(338229/500000)⟩,
   ⟨areaIndex (2,4,9),true,(169401/500000)⟩, ⟨areaIndex (2,4,5),true,(342503/1000000)⟩, ⟨areaIndex (2,5,7),false,(305079/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 316, 5, 329, 32, 33],⟨areaIndex (3,5,8),true,(34663/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[12, 317, 6, 330, 329, 19],⟨areaIndex (5,8,9),true,(31351/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[302, 0, 26, 331, 302],⟨areaIndex (2,8,9),false,(691911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 316, 267, 8, 15, 3, 326],⟨areaIndex (3,4,7),true,(132889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 317, 268, 9, 36, 3, 26],⟨areaIndex (3,5,7),true,(99631/500000)⟩⟩, .regular ⟨.polynomial 27,[9, 321],⟨areaIndex (2,3,5),true,(355281/500000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 359, 349],⟨areaIndex (0,1,3),true,(378299/1000000)⟩⟩, .regular ⟨.polynomial 50,[24, 356, 6],⟨areaIndex (0,3,5),true,(409881/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[357, 11, 324],⟨areaIndex (0,5,7),true,(15159/50000)⟩⟩, .regular ⟨.polynomial 34,[25, 340, 5],⟨areaIndex (2,3,4),true,(323571/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[285, 26, 5],⟨areaIndex (2,5,7),false,(76257/125000)⟩⟩, .regular ⟨.polynomial 0,[286, 340, 10],⟨areaIndex (2,3,8),false,(168837/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(168837/250000)⟩, ⟨areaIndex (2,5,7),false,(76257/125000)⟩, ⟨areaIndex (2,3,4),true,(323571/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(15159/50000)⟩, ⟨areaIndex (0,3,5),true,(409881/1000000)⟩, ⟨areaIndex (0,1,3),true,(378299/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(355281/500000)⟩, ⟨areaIndex (3,5,7),true,(99631/500000)⟩, ⟨areaIndex (3,4,7),true,(132889/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(691911/1000000)⟩, ⟨areaIndex (5,8,9),true,(31351/250000)⟩, ⟨areaIndex (3,5,8),true,(34663/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 36,[341, 17, 328],⟨areaIndex (2,5,7),true,(4938/15625)⟩⟩, .regular ⟨.polynomial 37,[18, 277, 326],⟨areaIndex (2,8,9),true,(1164/3125)⟩⟩,
   .regular ⟨.polynomial 51,[27, 340, 6, 4, 289],⟨areaIndex (0,3,4),true,(183751/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 338, 348, 341, 22],⟨areaIndex (3,5,9),true,(5683/50000)⟩⟩,
   .regular ⟨.polynomial 6,[26, 0, 344, 342, 291],⟨areaIndex (4,5,9),true,(713/6250)⟩⟩, .regular ⟨.polynomial 7,[11, 333, 346, 12, 6],⟨areaIndex (3,5,8),true,(69349/500000)⟩⟩,
   .regular ⟨.polynomial 8,[347, 36, 346, 334, 7],⟨areaIndex (5,8,9),true,(5017/40000)⟩⟩, .regular ⟨.polynomial 11,[295, 362, 6, 12, 10, 366, 325],⟨areaIndex (0,2,7),true,(175423/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[336, 353, 333, 14, 1, 36, 8],⟨areaIndex (5,7,9),true,(128797/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 350, 21, 297, 372, 15, 29],⟨areaIndex (0,3,8),true,(89153/500000)⟩⟩,
   .regular ⟨.polynomial 46,[253, 342, 350, 365, 368, 17, 326],⟨areaIndex (2,3,7),true,(24423/250000)⟩⟩, .regular ⟨.polynomial 16,[36, 341, 17, 374, 299, 23, 332],⟨areaIndex (2,4,8),true,(31311/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(31311/200000)⟩, ⟨areaIndex (2,3,7),true,(24423/250000)⟩, ⟨areaIndex (0,3,8),true,(89153/500000)⟩,
   ⟨areaIndex (5,7,9),true,(128797/1000000)⟩, ⟨areaIndex (0,2,7),true,(175423/1000000)⟩, ⟨areaIndex (5,8,9),true,(5017/40000)⟩,
   ⟨areaIndex (3,5,8),true,(69349/500000)⟩, ⟨areaIndex (4,5,9),true,(713/6250)⟩, ⟨areaIndex (3,5,9),true,(5683/50000)⟩,
   ⟨areaIndex (0,3,4),true,(183751/1000000)⟩, ⟨areaIndex (2,8,9),true,(1164/3125)⟩, ⟨areaIndex (2,5,7),true,(4938/15625)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 54,[37, 7, 16, 33, 300, 347, 299],⟨areaIndex (0,4,9),true,(56937/250000)⟩⟩, .regular ⟨.polynomial 53,[15, 4, 351, 289, 35, 345, 300],⟨areaIndex (4,7,9),true,(9639/100000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 379, 3],⟨areaIndex (0,2,3),true,(73223/200000)⟩⟩, .regular ⟨.polynomial 49,[4, 358, 23],⟨areaIndex (2,3,4),true,(323581/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[303, 5, 23],⟨areaIndex (2,5,7),false,(305023/500000)⟩⟩, .regular ⟨.polynomial 21,[5, 358, 347],⟨areaIndex (2,4,5),true,(68511/200000)⟩⟩,
   .regular ⟨.polynomial 22,[361, 294, 4],⟨areaIndex (2,4,9),true,(169419/500000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(676419/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(131489/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[344, 10, 386, 13, 385, 3, 359],⟨areaIndex (4,5,7),true,(3501/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[342, 352, 383, 385, 7, 6, 28],⟨areaIndex (2,3,8),true,(375681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[343, 353, 384, 386, 15, 366, 22],⟨areaIndex (2,7,8),true,(130051/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(130051/1000000)⟩, ⟨areaIndex (2,3,8),true,(375681/1000000)⟩, ⟨areaIndex (4,5,7),true,(3501/25000)⟩,
   ⟨areaIndex (2,3,4),false,(131489/200000)⟩, ⟨areaIndex (2,4,5),false,(676419/1000000)⟩, ⟨areaIndex (2,4,9),true,(169419/500000)⟩,
   ⟨areaIndex (2,4,5),true,(68511/200000)⟩, ⟨areaIndex (2,5,7),false,(305023/500000)⟩, ⟨areaIndex (2,3,4),true,(323581/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(73223/200000)⟩, ⟨areaIndex (4,7,9),true,(9639/100000)⟩, ⟨areaIndex (0,4,9),true,(56937/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[344, 354, 385, 387, 389, 32, 31],⟨areaIndex (3,7,8),true,(13841/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[4, 33, 368, 14, 38, 15, 388],⟨areaIndex (0,7,8),true,(117209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[313, 33, 25, 15, 398, 31, 396],⟨areaIndex (0,1,7),true,(24051/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[314, 21, 368, 4, 12, 315],⟨areaIndex (0,2,8),true,(76551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 356, 4, 369, 12, 366, 36],⟨areaIndex (3,4,8),true,(16779/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 357, 5, 370, 35, 36],⟨areaIndex (3,5,8),true,(1387/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[13, 358, 6, 371, 11, 25, 16],⟨areaIndex (4,8,9),true,(137121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 359, 7, 372, 371, 22],⟨areaIndex (5,8,9),true,(125433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[344, 0, 30, 373, 344],⟨areaIndex (2,8,9),false,(345941/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 358, 309, 9, 17, 4, 368],⟨areaIndex (3,4,7),true,(132899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 359, 310, 10, 40, 4, 30],⟨areaIndex (3,5,7),true,(199301/1000000)⟩⟩, .regular ⟨.polynomial 26,[10, 363],⟨areaIndex (1,3,5),true,(355289/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(355289/500000)⟩, ⟨areaIndex (3,5,7),true,(199301/1000000)⟩, ⟨areaIndex (3,4,7),true,(132899/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(345941/500000)⟩, ⟨areaIndex (5,8,9),true,(125433/1000000)⟩, ⟨areaIndex (4,8,9),true,(137121/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(1387/10000)⟩, ⟨areaIndex (3,4,8),true,(16779/125000)⟩, ⟨areaIndex (0,2,8),true,(76551/500000)⟩,
   ⟨areaIndex (0,1,7),true,(24051/125000)⟩, ⟨areaIndex (0,7,8),true,(117209/1000000)⟩, ⟨areaIndex (3,7,8),true,(13841/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 27,[11, 364],⟨areaIndex (2,3,5),true,(355289/500000)⟩⟩, .regular ⟨.polynomial 28,[10, 402, 392],⟨areaIndex (0,1,3),true,(47301/125000)⟩⟩,
   .regular ⟨.polynomial 50,[28, 399, 8],⟨areaIndex (0,3,5),true,(205003/500000)⟩⟩, .regular ⟨.polynomial 30,[400, 13, 367],⟨areaIndex (0,5,7),true,(303209/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[29, 383, 6],⟨areaIndex (2,3,4),true,(323591/1000000)⟩⟩, .regular ⟨.polynomial 35,[328, 30, 6],⟨areaIndex (2,5,7),false,(610007/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[329, 383, 12],⟨areaIndex (2,3,8),false,(6753/10000)⟩⟩, .regular ⟨.polynomial 36,[384, 19, 371],⟨areaIndex (2,5,7),true,(316051/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 320, 369],⟨areaIndex (2,8,9),true,(372499/1000000)⟩⟩, .regular ⟨.polynomial 51,[30, 383, 6, 4, 332],⟨areaIndex (0,3,4),true,(91909/500000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 381, 391, 384, 25],⟨areaIndex (3,5,9),true,(113671/1000000)⟩⟩, .regular ⟨.polynomial 6,[29, 0, 387, 385, 334],⟨areaIndex (4,5,9),true,(114091/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(114091/1000000)⟩, ⟨areaIndex (3,5,9),true,(113671/1000000)⟩, ⟨areaIndex (0,3,4),true,(91909/500000)⟩,
   ⟨areaIndex (2,8,9),true,(372499/1000000)⟩, ⟨areaIndex (2,5,7),true,(316051/1000000)⟩, ⟨areaIndex (2,3,8),false,(6753/10000)⟩,
   ⟨areaIndex (2,5,7),false,(610007/1000000)⟩, ⟨areaIndex (2,3,4),true,(323591/1000000)⟩, ⟨areaIndex (0,5,7),true,(303209/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(205003/500000)⟩, ⟨areaIndex (0,1,3),true,(47301/125000)⟩, ⟨areaIndex (2,3,5),true,(355289/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 8,[389, 39, 388, 376, 6],⟨areaIndex (5,8,9),true,(125441/1000000)⟩⟩, .regular ⟨.polynomial 11,[337, 404, 5, 11, 9, 408, 367],⟨areaIndex (0,2,7),true,(43867/250000)⟩⟩,
   .regular ⟨.polynomial 12,[378, 395, 375, 13, 1, 39, 7],⟨areaIndex (5,7,9),true,(32203/250000)⟩⟩, .regular ⟨.polynomial 44,[5, 392, 22, 339, 414, 14, 31],⟨areaIndex (0,3,8),true,(35667/200000)⟩⟩,
   .regular ⟨.polynomial 45,[415, 392, 21, 340, 39, 393, 32],⟨areaIndex (0,8,9),true,(183287/1000000)⟩⟩, .regular ⟨.polynomial 46,[296, 385, 393, 408, 411, 18, 369],⟨areaIndex (2,3,7),true,(19539/200000)⟩⟩,
   .regular ⟨.polynomial 47,[413, 32, 18, 397, 297, 20, 341],⟨areaIndex (1,4,7),true,(106323/1000000)⟩⟩, .regular ⟨.polynomial 15,[17, 385, 19, 418, 425, 26, 376],⟨areaIndex (1,4,8),true,(129463/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 386, 19, 419, 344, 27, 377],⟨areaIndex (2,4,8),true,(6263/40000)⟩⟩, .regular ⟨.polynomial 54,[42, 9, 18, 38, 345, 392, 344],⟨areaIndex (0,4,9),true,(227831/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 7, 396, 334, 40, 390, 345],⟨areaIndex (4,7,9),true,(24101/250000)⟩⟩, .regular ⟨.polynomial 19,[9, 424, 5],⟨areaIndex (0,2,3),true,(366163/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(366163/1000000)⟩, ⟨areaIndex (4,7,9),true,(24101/250000)⟩, ⟨areaIndex (0,4,9),true,(227831/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(6263/40000)⟩, ⟨areaIndex (1,4,8),true,(129463/1000000)⟩, ⟨areaIndex (1,4,7),true,(106323/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(19539/200000)⟩, ⟨areaIndex (0,8,9),true,(183287/1000000)⟩, ⟨areaIndex (0,3,8),true,(35667/200000)⟩,
   ⟨areaIndex (5,7,9),true,(32203/250000)⟩, ⟨areaIndex (0,2,7),true,(43867/250000)⟩, ⟨areaIndex (5,8,9),true,(125441/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 48,[415, 5, 26],⟨areaIndex (1,3,4),true,(166111/500000)⟩⟩, .regular ⟨.polynomial 49,[7, 404, 27],⟨areaIndex (2,3,4),true,(161797/500000)⟩⟩,
   .regular ⟨.polynomial 52,[349, 8, 27],⟨areaIndex (2,5,7),false,(152501/250000)⟩⟩, .regular ⟨.polynomial 21,[6, 404, 393],⟨areaIndex (2,4,5),true,(13703/40000)⟩⟩,
   .regular ⟨.polynomial 22,[407, 340, 5],⟨areaIndex (2,4,9),true,(84713/250000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(338203/500000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(26297/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[387, 397, 428, 430, 29, 6, 31],⟨areaIndex (1,3,8),true,(383719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[388, 398, 429, 431, 18, 411, 24],⟨areaIndex (2,7,8),true,(130059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[389, 399, 430, 432, 434, 35, 34],⟨areaIndex (3,7,8),true,(55367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[389, 21, 17, 431, 442, 313, 428],⟨areaIndex (1,2,8),true,(50399/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[4, 37, 414, 17, 43, 19, 434],⟨areaIndex (0,7,8),true,(117221/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(117221/1000000)⟩, ⟨areaIndex (1,2,8),true,(50399/500000)⟩, ⟨areaIndex (3,7,8),true,(55367/500000)⟩,
   ⟨areaIndex (2,7,8),true,(130059/1000000)⟩, ⟨areaIndex (1,3,8),true,(383719/1000000)⟩, ⟨areaIndex (2,3,4),false,(26297/40000)⟩,
   ⟨areaIndex (2,4,5),false,(338203/500000)⟩, ⟨areaIndex (2,4,9),true,(84713/250000)⟩, ⟨areaIndex (2,4,5),true,(13703/40000)⟩,
   ⟨areaIndex (2,5,7),false,(152501/250000)⟩, ⟨areaIndex (2,3,4),true,(161797/500000)⟩, ⟨areaIndex (1,3,4),true,(166111/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 38, 415, 18, 1, 4, 16],⟨areaIndex (1,7,8),true,(145079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[360, 38, 29, 19, 445, 35, 443],⟨areaIndex (0,1,7),true,(48113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 402, 5, 415, 12, 412, 40],⟨areaIndex (3,4,8),true,(67119/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 403, 6, 416, 38, 40],⟨areaIndex (3,5,8),true,(69359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[13, 404, 7, 417, 11, 28, 17],⟨areaIndex (4,8,9),true,(68569/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 405, 8, 418, 417, 26],⟨areaIndex (5,8,9),true,(31361/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[390, 0, 33, 419, 390],⟨areaIndex (2,8,9),false,(691871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 404, 355, 10, 17, 4, 414],⟨areaIndex (3,4,7),true,(132903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 405, 356, 11, 43, 4, 33],⟨areaIndex (3,5,7),true,(49829/250000)⟩⟩, .regular ⟨.polynomial 27,[11, 409],⟨areaIndex (2,3,5),true,(88823/125000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 447, 437],⟨areaIndex (0,1,3),true,(94613/250000)⟩⟩, .regular ⟨.polynomial 50,[31, 444, 7],⟨areaIndex (0,3,5),true,(410053/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(410053/1000000)⟩, ⟨areaIndex (0,1,3),true,(94613/250000)⟩, ⟨areaIndex (2,3,5),true,(88823/125000)⟩,
   ⟨areaIndex (3,5,7),true,(49829/250000)⟩, ⟨areaIndex (3,4,7),true,(132903/1000000)⟩, ⟨areaIndex (2,8,9),false,(691871/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(31361/250000)⟩, ⟨areaIndex (4,8,9),true,(68569/500000)⟩, ⟨areaIndex (3,5,8),true,(69359/500000)⟩,
   ⟨areaIndex (3,4,8),true,(67119/500000)⟩, ⟨areaIndex (0,1,7),true,(48113/250000)⟩, ⟨areaIndex (1,7,8),true,(145079/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 30,[445, 12, 412],⟨areaIndex (0,5,7),true,(303221/1000000)⟩⟩, .regular ⟨.polynomial 33,[435, 12, 413],⟨areaIndex (1,5,7),true,(331079/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[32, 429, 6],⟨areaIndex (2,3,4),true,(161799/500000)⟩⟩, .regular ⟨.polynomial 35,[374, 33, 6],⟨areaIndex (2,5,7),false,(609989/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[375, 429, 12],⟨areaIndex (2,3,8),false,(337641/500000)⟩⟩, .regular ⟨.polynomial 36,[430, 20, 417],⟨areaIndex (2,5,7),true,(316059/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[21, 366, 415],⟨areaIndex (2,8,9),true,(372507/1000000)⟩⟩, .regular ⟨.polynomial 51,[31, 429, 7, 4, 378],⟨areaIndex (0,3,4),true,(91921/500000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 427, 437, 430, 25],⟨areaIndex (3,5,9),true,(4547/40000)⟩⟩, .regular ⟨.polynomial 7,[11, 421, 434, 12, 5],⟨areaIndex (3,5,8),true,(34681/250000)⟩⟩,
   .regular ⟨.polynomial 8,[435, 43, 434, 422, 6],⟨areaIndex (5,8,9),true,(125447/1000000)⟩⟩, .regular ⟨.polynomial 11,[383, 450, 5, 12, 10, 454, 413],⟨areaIndex (0,2,7),true,(87743/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(87743/500000)⟩, ⟨areaIndex (5,8,9),true,(125447/1000000)⟩, ⟨areaIndex (3,5,8),true,(34681/250000)⟩,
   ⟨areaIndex (3,5,9),true,(4547/40000)⟩, ⟨areaIndex (0,3,4),true,(91921/500000)⟩, ⟨areaIndex (2,8,9),true,(372507/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(316059/1000000)⟩, ⟨areaIndex (2,3,8),false,(337641/500000)⟩, ⟨areaIndex (2,5,7),false,(609989/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(161799/500000)⟩, ⟨areaIndex (1,5,7),true,(331079/1000000)⟩, ⟨areaIndex (0,5,7),true,(303221/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 12,[424, 441, 421, 14, 1, 42, 7],⟨areaIndex (5,7,9),true,(64409/500000)⟩⟩, .regular ⟨.polynomial 44,[5, 438, 22, 385, 460, 15, 31],⟨areaIndex (0,3,8),true,(35669/200000)⟩⟩,
   .regular ⟨.polynomial 45,[461, 438, 21, 386, 40, 439, 32],⟨areaIndex (0,8,9),true,(183309/1000000)⟩⟩, .regular ⟨.polynomial 46,[342, 431, 439, 454, 457, 18, 415],⟨areaIndex (2,3,7),true,(97697/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[2, 461, 6],⟨areaIndex (0,3,5),true,(410069/1000000)⟩⟩, .regular ⟨.polynomial 56,[462, 2, 6],⟨areaIndex (0,5,9),true,(100439/250000)⟩⟩,
   .regular ⟨.polynomial 49,[2, 445, 22],⟨areaIndex (2,3,4),true,(809/2500)⟩⟩, .regular ⟨.polynomial 52,[390, 3, 22],⟨areaIndex (2,5,7),false,(609987/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,5),false,(1691/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[425, 435, 466, 468, 9, 448, 15],⟨areaIndex (2,7,8),true,(65031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[425, 11, 7, 467, 478, 349, 464],⟨areaIndex (1,2,8),true,(100799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 435, 1, 448, 25, 26],⟨areaIndex (3,5,8),true,(5549/40000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(5549/40000)⟩, ⟨areaIndex (1,2,8),true,(100799/1000000)⟩, ⟨areaIndex (2,7,8),true,(65031/500000)⟩,
   ⟨areaIndex (2,4,5),false,(1691/2500)⟩, ⟨areaIndex (2,5,7),false,(609987/1000000)⟩, ⟨areaIndex (2,3,4),true,(809/2500)⟩,
   ⟨areaIndex (0,5,9),true,(100439/250000)⟩, ⟨areaIndex (0,3,5),true,(410069/1000000)⟩, ⟨areaIndex (2,3,7),true,(97697/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(183309/1000000)⟩, ⟨areaIndex (0,3,8),true,(35669/200000)⟩, ⟨areaIndex (5,7,9),true,(64409/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 436, 2, 449, 448, 11],⟨areaIndex (5,8,9),true,(15681/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[421, 0, 18, 450, 421],⟨areaIndex (2,8,9),false,(691867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 435, 386, 4, 28, 2, 17],⟨areaIndex (3,5,7),true,(199321/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(199321/1000000)⟩, ⟨areaIndex (2,8,9),false,(691867/1000000)⟩, ⟨areaIndex (5,8,9),true,(15681/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(410069/1000000)⟩, ⟨areaIndex (0,3,8),true,(35669/200000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(303221/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(100439/250000)⟩, ⟨areaIndex (1,2,8),true,(100799/1000000)⟩, ⟨areaIndex (1,5,7),true,(331079/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (2,4,5),false,(1691/2500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,7),true,(199321/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(64409/500000)⟩, ⟨areaIndex (5,8,9),true,(15681/125000)⟩]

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
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpppmStage0
