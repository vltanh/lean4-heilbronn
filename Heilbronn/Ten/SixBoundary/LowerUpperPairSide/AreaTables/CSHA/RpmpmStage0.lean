module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RpmpmStage0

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩,
   ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩, ⟨areaIndex (0,5,9),false,(878701/1000000)⟩, ⟨areaIndex (0,4,5),false,(76669298353/100000000000)⟩,
   ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,7),false,(71529969509/100000000000)⟩,
   ⟨areaIndex (0,2,5),false,(76669298353/100000000000)⟩, ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(93854262381/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(57734733/250000000)⟩, ⟨areaIndex (0,1,9),true,(20199922179/200000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(76245780327/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (71529969509/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (76669298353/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (93854262381/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (57734733/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (20199922179/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (76245780327/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,3,5,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 1 5 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 2 5 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 5 7 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 5 0 3 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 7 0 1 3 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 4 8 0 2 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 9 0 1 3 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 9 0 2 3 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 9 0 2 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 9 1 2 4 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 8 0 3 5 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 8 9 0 3 5 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,5,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,3,4,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,4,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,5,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 0 7 1 2 5 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 3 7 0 2 5 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 4 7 0 2 3 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,4,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,5,8,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,3,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def terms49 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,3,5,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((1),[(2,5,7),(0,5,7)]), ((1023/1000),[(2,5,7)]), ((1023/1000),[(0,2,7)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 2) (c := 1) (d := 0) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .affine (2,5,7,9)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,5,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,3,4) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨0,2,3,4,5⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,2,3,7)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,2,4,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 48, 21],⟨areaIndex (0,5,7),false,(692701/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 44, 21],⟨areaIndex (0,3,8),false,(692701/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 45, 14],⟨areaIndex (0,8,9),false,(692701/1000000)⟩⟩, .regular ⟨.polynomial 3,[59, 52, 57, 54, 13],⟨areaIndex (0,2,5),true,(13129/125000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 46, 51, 48, 10],⟨areaIndex (0,7,9),true,(5149/50000)⟩⟩, .regular ⟨.polynomial 5,[61, 32, 1, 43, 12],⟨areaIndex (1,2,5),true,(53537/500000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 27, 54, 38, 12],⟨areaIndex (2,3,7),true,(97893/1000000)⟩⟩, .regular ⟨.polynomial 7,[56, 25, 55, 27, 5],⟨areaIndex (3,5,7),true,(5283/50000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 35, 50, 2, 10],⟨areaIndex (0,2,5),true,(71243/500000)⟩⟩, .regular ⟨.polynomial 9,[55, 28, 51, 34, 15],⟨areaIndex (4,5,9),true,(5149/50000)⟩⟩,
   .regular ⟨.polynomial 10,[59, 24, 53, 2, 9],⟨areaIndex (3,5,8),true,(671/6250)⟩⟩, .regular ⟨.polynomial 11,[54, 24, 53, 25, 10],⟨areaIndex (5,8,9),true,(5283/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(5283/50000)⟩, ⟨areaIndex (3,5,8),true,(671/6250)⟩, ⟨areaIndex (4,5,9),true,(5149/50000)⟩,
   ⟨areaIndex (0,2,5),true,(71243/500000)⟩, ⟨areaIndex (3,5,7),true,(5283/50000)⟩, ⟨areaIndex (2,3,7),true,(97893/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(53537/500000)⟩, ⟨areaIndex (0,7,9),true,(5149/50000)⟩, ⟨areaIndex (0,2,5),true,(13129/125000)⟩,
   ⟨areaIndex (0,8,9),false,(692701/1000000)⟩, ⟨areaIndex (0,3,8),false,(692701/1000000)⟩, ⟨areaIndex (0,5,7),false,(692701/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 39, 54, 50, 14],⟨areaIndex (0,2,9),true,(1727/12500)⟩⟩, .regular ⟨.polynomial 13,[55, 24, 8, 1, 10],⟨areaIndex (5,7,9),true,(54441/500000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 61, 0, 69, 48, 62, 20],⟨areaIndex (1,7,9),true,(30469/250000)⟩⟩, .regular ⟨.polynomial 15,[44, 62, 1, 66, 42, 63, 21],⟨areaIndex (2,7,9),true,(32899/250000)⟩⟩,
   .regular ⟨.polynomial 16,[30, 63, 27, 65, 4, 64, 14],⟨areaIndex (5,7,9),true,(23969/200000)⟩⟩, .regular ⟨.polynomial 17,[65, 44, 34, 8, 64, 46, 18],⟨areaIndex (0,7,9),true,(107457/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[73, 47, 67, 57, 72, 11, 21],⟨areaIndex (0,2,7),true,(58673/500000)⟩⟩, .regular ⟨.polynomial 19,[70, 34, 51, 64, 10, 42, 25],⟨areaIndex (2,4,8),true,(56487/500000)⟩⟩,
   .regular ⟨.polynomial 20,[75, 3, 68, 54, 73, 39, 24],⟨areaIndex (1,3,7),true,(26023/250000)⟩⟩, .regular ⟨.polynomial 21,[72, 4, 69, 48, 2, 40, 25],⟨areaIndex (2,3,7),true,(14671/125000)⟩⟩,
   .regular ⟨.polynomial 22,[72, 5, 52, 64, 3, 12, 22],⟨areaIndex (0,4,7),true,(108887/1000000)⟩⟩, .regular ⟨.polynomial 23,[63, 6, 53, 57, 62, 13, 23],⟨areaIndex (1,4,7),true,(18733/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(18733/200000)⟩, ⟨areaIndex (0,4,7),true,(108887/1000000)⟩, ⟨areaIndex (2,3,7),true,(14671/125000)⟩,
   ⟨areaIndex (1,3,7),true,(26023/250000)⟩, ⟨areaIndex (2,4,8),true,(56487/500000)⟩, ⟨areaIndex (0,2,7),true,(58673/500000)⟩,
   ⟨areaIndex (0,7,9),true,(107457/1000000)⟩, ⟨areaIndex (5,7,9),true,(23969/200000)⟩, ⟨areaIndex (2,7,9),true,(32899/250000)⟩,
   ⟨areaIndex (1,7,9),true,(30469/250000)⟩, ⟨areaIndex (5,7,9),true,(54441/500000)⟩, ⟨areaIndex (0,2,9),true,(1727/12500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[73, 35, 43, 65, 71, 38, 28],⟨areaIndex (3,7,8),true,(93137/1000000)⟩⟩, .regular ⟨.polynomial 25,[74, 36, 69, 41, 73, 13, 22],⟨areaIndex (3,5,7),true,(144817/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[74, 3, 50],⟨areaIndex (0,3,4),true,(294887/1000000)⟩⟩, .regular ⟨.polynomial 27,[33, 75, 1],⟨areaIndex (0,5,7),false,(160221/250000)⟩⟩,
   .regular ⟨.polynomial 28,[76, 69, 3],⟨areaIndex (0,3,8),true,(279137/1000000)⟩⟩, .regular ⟨.polynomial 29,[70, 11, 40],⟨areaIndex (0,8,9),true,(293457/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[63, 15, 41],⟨areaIndex (1,8,9),true,(76969/250000)⟩⟩, .regular ⟨.polynomial 31,[9, 61, 55],⟨areaIndex (2,3,4),true,(37921/125000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 60, 47],⟨areaIndex (2,4,5),true,(149487/500000)⟩⟩, .regular ⟨.polynomial 33,[59, 17, 44],⟨areaIndex (2,8,9),true,(79399/250000)⟩⟩,
   .regular ⟨.polynomial 34,[80],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 35,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(79399/250000)⟩,
   ⟨areaIndex (2,4,5),true,(149487/500000)⟩, ⟨areaIndex (2,3,4),true,(37921/125000)⟩, ⟨areaIndex (1,8,9),true,(76969/250000)⟩,
   ⟨areaIndex (0,8,9),true,(293457/1000000)⟩, ⟨areaIndex (0,3,8),true,(279137/1000000)⟩, ⟨areaIndex (0,5,7),false,(160221/250000)⟩,
   ⟨areaIndex (0,3,4),true,(294887/1000000)⟩, ⟨areaIndex (3,5,7),true,(144817/1000000)⟩, ⟨areaIndex (3,7,8),true,(93137/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,4),false,(350513/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[43, 11, 81, 85, 89, 74, 71],⟨areaIndex (1,7,9),true,(157927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[44, 12, 82, 86, 25, 69, 65],⟨areaIndex (2,7,9),true,(164051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[45, 28, 82, 10, 90, 4],⟨areaIndex (0,2,8),true,(7067/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[45, 55, 83, 85, 93, 16, 76],⟨areaIndex (1,7,8),true,(57821/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[46, 56, 84, 86, 22, 71, 70],⟨areaIndex (2,7,8),true,(23703/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,2, true⟩,[14, 56, 83, 85, 51, 50],⟨areaIndex (0,2,8),false,(647979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[15, 57, 84, 86, 16, 68, 67],⟨areaIndex (3,4,8),true,(15287/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[16, 58, 85, 87, 93, 18],⟨areaIndex (3,5,8),true,(60861/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[17, 59, 86, 88, 87, 28],⟨areaIndex (5,8,9),true,(59049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,9, true⟩,[50, 0, 16, 89, 50],⟨areaIndex (0,8,9),false,(667603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,2, true⟩,[0, 58, 29, 88, 4, 54],⟨areaIndex (0,2,7),false,(147479/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(147479/250000)⟩, ⟨areaIndex (0,8,9),false,(667603/1000000)⟩, ⟨areaIndex (5,8,9),true,(59049/500000)⟩,
   ⟨areaIndex (3,5,8),true,(60861/500000)⟩, ⟨areaIndex (3,4,8),true,(15287/125000)⟩, ⟨areaIndex (0,2,8),false,(647979/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(23703/200000)⟩, ⟨areaIndex (1,7,8),true,(57821/500000)⟩, ⟨areaIndex (0,2,8),true,(7067/62500)⟩,
   ⟨areaIndex (2,7,9),true,(164051/1000000)⟩, ⟨areaIndex (1,7,9),true,(157927/1000000)⟩, ⟨areaIndex (2,3,4),false,(350513/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 59, 30, 89, 21, 4, 70],⟨areaIndex (3,4,7),true,(125839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[2, 60, 31, 90, 98, 4, 68],⟨areaIndex (3,5,7),true,(5667/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[53, 0, 86, 29, 53],⟨areaIndex (1,5,7),false,(352361/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,0,2, true⟩,[0, 65, 10, 86, 107, 60, 3],⟨areaIndex (0,2,8),false,(314957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,1,9, true⟩,[54, 6, 21, 87, 54],⟨areaIndex (1,8,9),false,(763387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,2, true⟩,[0, 64, 15, 12, 109, 1, 60],⟨areaIndex (0,2,7),false,(292433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[17, 5, 84, 32, 19, 103, 100],⟨areaIndex (0,5,7),true,(66811/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[18, 6, 85, 33, 15, 26, 100],⟨areaIndex (0,7,8),true,(7581/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[20, 6, 85, 34, 112, 111, 110],⟨areaIndex (0,1,7),true,(1113/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[21, 7, 86, 35, 21],⟨areaIndex (2,5,7),false,(19009/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[0, 72, 16, 86, 67, 4],⟨areaIndex (0,2,8),false,(155419/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 73, 17, 87, 27, 84, 10],⟨areaIndex (3,4,8),true,(130183/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(130183/1000000)⟩, ⟨areaIndex (0,2,8),false,(155419/250000)⟩, ⟨areaIndex (2,5,7),false,(19009/31250)⟩,
   ⟨areaIndex (0,1,7),true,(1113/10000)⟩, ⟨areaIndex (0,7,8),true,(7581/62500)⟩, ⟨areaIndex (0,5,7),true,(66811/200000)⟩,
   ⟨areaIndex (0,2,7),false,(292433/500000)⟩, ⟨areaIndex (1,8,9),false,(763387/1000000)⟩, ⟨areaIndex (0,2,8),false,(314957/500000)⟩,
   ⟨areaIndex (1,5,7),false,(352361/500000)⟩, ⟨areaIndex (3,5,7),true,(5667/31250)⟩, ⟨areaIndex (3,4,7),true,(125839/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 74, 18, 88, 92, 10],⟨areaIndex (3,5,8),true,(133829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 75, 19, 89, 88, 44],⟨areaIndex (5,8,9),true,(124427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[62, 0, 28, 90, 113, 68, 109],⟨areaIndex (0,3,8),false,(313879/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[63, 1, 29, 91, 28, 105],⟨areaIndex (0,5,8),true,(27259/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[64, 2, 30, 92, 64],⟨areaIndex (2,8,9),false,(86611/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, true⟩,[0, 76, 26, 23, 6, 72],⟨areaIndex (0,2,7),false,(36483/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 77, 27, 24, 34, 6, 88],⟨areaIndex (3,4,7),true,(130039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[2, 78, 28, 25, 99, 6, 86],⟨areaIndex (3,5,7),true,(183333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[3, 79, 29, 26, 35, 83, 58],⟨areaIndex (4,5,7),true,(122353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[4, 80, 30, 27, 96, 7],⟨areaIndex (5,7,9),true,(122609/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[76, 118, 2],⟨areaIndex (0,5,7),false,(9412/15625)⟩⟩, .regular ⟨.polynomial 37,[116, 7, 86],⟨areaIndex (0,4,5),true,(73759/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(73759/250000)⟩, ⟨areaIndex (0,5,7),false,(9412/15625)⟩, ⟨areaIndex (5,7,9),true,(122609/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(122353/1000000)⟩, ⟨areaIndex (3,5,7),true,(183333/1000000)⟩, ⟨areaIndex (3,4,7),true,(130039/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(36483/62500)⟩, ⟨areaIndex (2,8,9),false,(86611/125000)⟩, ⟨areaIndex (0,5,8),true,(27259/250000)⟩,
   ⟨areaIndex (0,3,8),false,(313879/500000)⟩, ⟨areaIndex (5,8,9),true,(124427/1000000)⟩, ⟨areaIndex (3,5,8),true,(133829/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 38,[100, 30, 86],⟨areaIndex (2,5,7),true,(60903/200000)⟩⟩, .regular ⟨.polynomial 39,[31, 34, 84],⟨areaIndex (2,8,9),true,(187783/500000)⟩⟩,
   .regular ⟨.polynomial 4,[122, 116, 121, 19, 80],⟨areaIndex (0,7,9),true,(108807/1000000)⟩⟩, .regular ⟨.polynomial 5,[131, 102, 40, 113, 82],⟨areaIndex (1,2,5),true,(130387/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[127, 95, 125, 107, 40],⟨areaIndex (0,3,9),true,(94839/1000000)⟩⟩, .regular ⟨.polynomial 41,[109, 99, 108, 102, 40],⟨areaIndex (3,5,9),true,(20881/200000)⟩⟩,
   .regular ⟨.polynomial 42,[43, 17, 127, 106, 42],⟨areaIndex (0,5,8),true,(56163/500000)⟩⟩, .regular ⟨.polynomial 9,[7, 1, 121, 104, 85],⟨areaIndex (4,5,9),true,(108507/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[129, 94, 1, 12, 9],⟨areaIndex (3,5,8),true,(141333/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 11, 123, 95, 10],⟨areaIndex (5,8,9),true,(13001/100000)⟩⟩,
   .regular ⟨.polynomial 16,[96, 5, 93, 131, 0, 130, 19],⟨areaIndex (5,7,9),true,(34031/250000)⟩⟩, .regular ⟨.polynomial 43,[7, 8, 110, 26, 121, 28, 85],⟨areaIndex (0,2,7),true,(125703/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(125703/1000000)⟩, ⟨areaIndex (5,7,9),true,(34031/250000)⟩, ⟨areaIndex (5,8,9),true,(13001/100000)⟩,
   ⟨areaIndex (3,5,8),true,(141333/1000000)⟩, ⟨areaIndex (4,5,9),true,(108507/1000000)⟩, ⟨areaIndex (0,5,8),true,(56163/500000)⟩,
   ⟨areaIndex (3,5,9),true,(20881/200000)⟩, ⟨areaIndex (0,3,9),true,(94839/1000000)⟩, ⟨areaIndex (1,2,5),true,(130387/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(108807/1000000)⟩, ⟨areaIndex (2,8,9),true,(187783/500000)⟩, ⟨areaIndex (2,5,7),true,(60903/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[132, 111, 101, 49, 7, 11, 48],⟨areaIndex (0,7,9),true,(16451/125000)⟩⟩, .regular ⟨.polynomial 44,[50, 102, 112, 133, 72, 17, 89],⟨areaIndex (2,3,7),true,(65903/500000)⟩⟩,
   .regular ⟨.polynomial 45,[137, 17, 135, 116, 51, 19, 50],⟨areaIndex (0,4,7),true,(71157/500000)⟩⟩, .regular ⟨.polynomial 19,[138, 102, 119, 132, 52, 27, 93],⟨areaIndex (2,4,8),true,(34807/250000)⟩⟩,
   .regular ⟨.polynomial 24,[137, 99, 10, 32, 11, 102, 92],⟨areaIndex (3,7,8),true,(97901/1000000)⟩⟩, .regular ⟨.polynomial 26,[137, 2, 22],⟨areaIndex (0,3,4),true,(365353/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[138, 34, 1],⟨areaIndex (0,3,8),true,(312197/1000000)⟩⟩, .regular ⟨.polynomial 46,[136, 12, 106],⟨areaIndex (0,4,5),true,(149163/500000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 96, 10],⟨areaIndex (0,8,9),false,(127273/200000)⟩⟩, .regular ⟨.polynomial 29,[37, 8, 104],⟨areaIndex (0,8,9),true,(21619/62500)⟩⟩,
   .regular ⟨.polynomial 31,[8, 124, 27],⟨areaIndex (2,3,4),true,(70969/200000)⟩⟩, .regular ⟨.polynomial 48,[9, 53, 6],⟨areaIndex (2,3,8),true,(174111/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(174111/500000)⟩, ⟨areaIndex (2,3,4),true,(70969/200000)⟩, ⟨areaIndex (0,8,9),true,(21619/62500)⟩,
   ⟨areaIndex (0,8,9),false,(127273/200000)⟩, ⟨areaIndex (0,4,5),true,(149163/500000)⟩, ⟨areaIndex (0,3,8),true,(312197/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(365353/1000000)⟩, ⟨areaIndex (3,7,8),true,(97901/1000000)⟩, ⟨areaIndex (2,4,8),true,(34807/250000)⟩,
   ⟨areaIndex (0,4,7),true,(71157/500000)⟩, ⟨areaIndex (2,3,7),true,(65903/500000)⟩, ⟨areaIndex (0,7,9),true,(16451/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[8, 124, 111],⟨areaIndex (2,4,5),true,(81307/250000)⟩⟩, .support 49 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [23, 4] ⟨areaIndex (0,2,9),true,(70971/500000)⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (0,2,5),true,(149163/500000)⟩⟩, .regular ⟨.polynomial 36,[2],⟨areaIndex (2,3,4),false,(168693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[106, 32, 45, 148, 1, 64],⟨areaIndex (2,5,7),false,(22381/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[107, 33, 46, 149, 3, 132, 128],⟨areaIndex (2,7,9),true,(166819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[107, 117, 23, 147, 18, 132, 29],⟨areaIndex (2,7,8),true,(122623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,2, true⟩,[32, 117, 47, 24, 112, 37],⟨areaIndex (0,2,8),false,(122841/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[33, 118, 48, 25, 14, 129, 37],⟨areaIndex (3,4,8),true,(28391/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[34, 119, 49, 26, 147, 22],⟨areaIndex (5,8,9),true,(13253/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,2, false⟩,[110, 0, 12, 27, 7, 8],⟨areaIndex (0,2,8),true,(135581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,9, true⟩,[111, 1, 13, 28, 111],⟨areaIndex (0,8,9),false,(126769/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(126769/200000)⟩, ⟨areaIndex (0,2,8),true,(135581/1000000)⟩, ⟨areaIndex (5,8,9),true,(13253/100000)⟩,
   ⟨areaIndex (3,4,8),true,(28391/200000)⟩, ⟨areaIndex (0,2,8),false,(122841/200000)⟩, ⟨areaIndex (2,7,8),true,(122623/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(166819/1000000)⟩, ⟨areaIndex (2,5,7),false,(22381/40000)⟩, ⟨areaIndex (2,3,4),false,(168693/250000)⟩,
   ⟨areaIndex (0,2,5),true,(149163/500000)⟩, ⟨areaIndex (0,2,9),true,(70971/500000)⟩, ⟨areaIndex (2,4,5),true,(81307/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,0,2, true⟩,[0, 119, 23, 52, 4, 115],⟨areaIndex (0,2,7),false,(287803/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 120, 24, 53, 19, 4, 131],⟨areaIndex (3,4,7),true,(229/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[2, 121, 25, 54, 159, 29, 32],⟨areaIndex (3,5,7),true,(9929/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[11, 1, 141, 25, 12, 160, 19],⟨areaIndex (0,5,7),true,(352859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[12, 2, 142, 26, 5, 21, 157],⟨areaIndex (0,7,8),true,(66121/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[77, 2, 40, 27, 169, 168, 167],⟨areaIndex (0,1,7),true,(112973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, true⟩,[78, 3, 41, 28, 165, 120],⟨areaIndex (0,3,7),false,(340741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[79, 34, 143, 19, 16, 164],⟨areaIndex (0,5,8),true,(58823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[15, 130, 13, 144, 167, 122, 1],⟨areaIndex (0,3,8),false,(12097/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[16, 131, 14, 145, 22, 142, 7],⟨areaIndex (3,4,8),true,(144853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[17, 132, 15, 146, 150, 7],⟨areaIndex (3,5,8),true,(148357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[18, 133, 16, 147, 146, 36],⟨areaIndex (5,8,9),true,(17247/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(17247/125000)⟩, ⟨areaIndex (3,5,8),true,(148357/1000000)⟩, ⟨areaIndex (3,4,8),true,(144853/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(12097/20000)⟩, ⟨areaIndex (0,5,8),true,(58823/500000)⟩, ⟨areaIndex (0,3,7),false,(340741/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(112973/1000000)⟩, ⟨areaIndex (0,7,8),true,(66121/500000)⟩, ⟨areaIndex (0,5,7),true,(352859/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(9929/50000)⟩, ⟨areaIndex (3,4,7),true,(229/1600)⟩, ⟨areaIndex (0,2,7),false,(287803/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[120, 0, 46, 148, 120],⟨areaIndex (2,8,9),false,(679339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[0, 132, 19, 18, 24, 136, 41],⟨areaIndex (4,5,7),true,(12759/100000)⟩⟩,
   .regular ⟨.polynomial 50,[33, 136],⟨areaIndex (0,3,5),true,(697751/1000000)⟩⟩, .regular ⟨.polynomial 51,[34, 137],⟨areaIndex (2,3,5),true,(697751/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[130, 172, 13],⟨areaIndex (0,5,7),false,(587121/1000000)⟩⟩, .regular ⟨.polynomial 37,[170, 9, 140],⟨areaIndex (0,4,5),true,(151823/500000)⟩⟩,
   .regular ⟨.polynomial 38,[154, 23, 140],⟨areaIndex (2,5,7),true,(308623/1000000)⟩⟩, .regular ⟨.polynomial 39,[24, 25, 138],⟨areaIndex (2,8,9),true,(191221/500000)⟩⟩,
   .regular ⟨.polynomial 5,[184, 155, 29, 166, 135],⟨areaIndex (1,2,5),true,(132977/1000000)⟩⟩, .regular ⟨.polynomial 40,[180, 51, 6, 160, 93],⟨areaIndex (0,3,9),true,(98127/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 152, 161, 155, 30],⟨areaIndex (3,5,9),true,(13623/125000)⟩⟩, .regular ⟨.polynomial 42,[32, 12, 8, 159, 95],⟨areaIndex (0,5,8),true,(120341/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(120341/1000000)⟩, ⟨areaIndex (3,5,9),true,(13623/125000)⟩, ⟨areaIndex (0,3,9),true,(98127/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(132977/1000000)⟩, ⟨areaIndex (2,8,9),true,(191221/500000)⟩, ⟨areaIndex (2,5,7),true,(308623/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(151823/500000)⟩, ⟨areaIndex (0,5,7),false,(587121/1000000)⟩, ⟨areaIndex (2,3,5),true,(697751/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(697751/1000000)⟩, ⟨areaIndex (4,5,7),true,(12759/100000)⟩, ⟨areaIndex (2,8,9),false,(679339/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 9,[6, 1, 174, 157, 138],⟨areaIndex (4,5,9),true,(13889/125000)⟩⟩, .regular ⟨.polynomial 10,[10, 147, 1, 22, 8],⟨areaIndex (3,5,8),true,(75613/500000)⟩⟩,
   .regular ⟨.polynomial 16,[148, 4, 145, 11, 14, 182, 17],⟨areaIndex (5,7,9),true,(71793/500000)⟩⟩, .regular ⟨.polynomial 43,[6, 50, 162, 21, 173, 23, 137],⟨areaIndex (0,2,7),true,(13209/100000)⟩⟩,
   .regular ⟨.polynomial 17,[184, 163, 153, 37, 6, 9, 100],⟨areaIndex (0,7,9),true,(67569/500000)⟩⟩, .regular ⟨.polynomial 44,[38, 154, 164, 185, 39, 26, 141],⟨areaIndex (2,3,7),true,(137103/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[189, 16, 15, 168, 39, 28, 102],⟨areaIndex (0,4,7),true,(151107/1000000)⟩⟩, .regular ⟨.polynomial 19,[190, 154, 15, 184, 40, 21, 145],⟨areaIndex (2,4,8),true,(147469/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 151, 9, 27, 10, 154, 144],⟨areaIndex (3,7,8),true,(20127/200000)⟩⟩, .regular ⟨.polynomial 26,[189, 2, 31],⟨areaIndex (0,3,4),true,(12101/31250)⟩⟩,
   .regular ⟨.polynomial 28,[190, 29, 1],⟨areaIndex (0,3,8),true,(325877/1000000)⟩⟩, .regular ⟨.polynomial 46,[188, 11, 158],⟨areaIndex (0,4,5),true,(306341/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(306341/1000000)⟩, ⟨areaIndex (0,3,8),true,(325877/1000000)⟩, ⟨areaIndex (0,3,4),true,(12101/31250)⟩,
   ⟨areaIndex (3,7,8),true,(20127/200000)⟩, ⟨areaIndex (2,4,8),true,(147469/1000000)⟩, ⟨areaIndex (0,4,7),true,(151107/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(137103/1000000)⟩, ⟨areaIndex (0,7,9),true,(67569/500000)⟩, ⟨areaIndex (0,2,7),true,(13209/100000)⟩,
   ⟨areaIndex (5,7,9),true,(71793/500000)⟩, ⟨areaIndex (3,5,8),true,(75613/500000)⟩, ⟨areaIndex (4,5,9),true,(13889/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 47,[12, 148, 24],⟨areaIndex (0,8,9),false,(19387/31250)⟩⟩, .regular ⟨.polynomial 29,[32, 8, 156],⟨areaIndex (0,8,9),true,(18019/50000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 176, 36],⟨areaIndex (2,3,4),true,(93307/250000)⟩⟩, .regular ⟨.polynomial 48,[9, 44, 6],⟨areaIndex (2,3,8),true,(360361/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 176, 163],⟨areaIndex (2,4,5),true,(333469/1000000)⟩⟩, .support 49 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [21, 4] ⟨areaIndex (0,2,9),true,(30103/200000)⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (0,2,5),true,(306341/1000000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (2,4,5),false,(156693/250000)⟩⟩,
   .regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,4),false,(666531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[159, 42, 41, 201, 2, 117],⟨areaIndex (2,5,7),false,(536799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[160, 43, 42, 202, 4, 185, 181],⟨areaIndex (2,7,9),true,(84803/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[160, 170, 23, 200, 19, 185, 28],⟨areaIndex (2,7,8),true,(15487/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(15487/125000)⟩, ⟨areaIndex (2,7,9),true,(84803/500000)⟩, ⟨areaIndex (2,5,7),false,(536799/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(666531/1000000)⟩, ⟨areaIndex (2,4,5),false,(156693/250000)⟩, ⟨areaIndex (0,2,5),true,(306341/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(30103/200000)⟩, ⟨areaIndex (2,4,5),true,(333469/1000000)⟩, ⟨areaIndex (2,3,8),true,(360361/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(93307/250000)⟩, ⟨areaIndex (0,8,9),true,(18019/50000)⟩, ⟨areaIndex (0,8,9),false,(19387/31250)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,0,2, true⟩,[31, 170, 43, 24, 165, 47],⟨areaIndex (0,2,8),false,(606083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[32, 171, 44, 25, 15, 182, 47],⟨areaIndex (3,4,8),true,(3747/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[33, 172, 45, 26, 200, 23],⟨areaIndex (5,8,9),true,(871/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,2, false⟩,[163, 0, 13, 27, 8, 9],⟨areaIndex (0,2,8),true,(36563/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,9, true⟩,[164, 1, 14, 28, 164],⟨areaIndex (0,8,9),false,(619/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,2, true⟩,[0, 172, 24, 48, 4, 168],⟨areaIndex (0,2,7),false,(570539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 173, 25, 49, 20, 4, 184],⟨areaIndex (3,4,7),true,(149623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[2, 174, 26, 50, 40, 29, 32],⟨areaIndex (3,5,7),true,(206663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[11, 1, 194, 26, 13, 41, 20],⟨areaIndex (0,5,7),true,(360953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[12, 2, 195, 27, 5, 22, 210],⟨areaIndex (0,7,8),true,(68723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, true⟩,[130, 2, 39, 28, 217, 172],⟨areaIndex (0,3,7),false,(326873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[131, 33, 195, 19, 16, 44],⟨areaIndex (0,5,8),true,(122621/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(122621/1000000)⟩, ⟨areaIndex (0,3,7),false,(326873/1000000)⟩, ⟨areaIndex (0,7,8),true,(68723/500000)⟩,
   ⟨areaIndex (0,5,7),true,(360953/1000000)⟩, ⟨areaIndex (3,5,7),true,(206663/1000000)⟩, ⟨areaIndex (3,4,7),true,(149623/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(570539/1000000)⟩, ⟨areaIndex (0,8,9),false,(619/1000)⟩, ⟨areaIndex (0,2,8),true,(36563/250000)⟩,
   ⟨areaIndex (5,8,9),true,(871/6250)⟩, ⟨areaIndex (3,4,8),true,(3747/25000)⟩, ⟨areaIndex (0,2,8),false,(606083/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[14, 182, 12, 196, 177, 6],⟨areaIndex (0,2,8),false,(599881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[15, 183, 13, 197, 220, 175, 2],⟨areaIndex (0,3,8),false,(295427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[16, 184, 14, 198, 23, 195, 7],⟨areaIndex (3,4,8),true,(151359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[17, 185, 15, 199, 47, 7],⟨areaIndex (3,5,8),true,(156689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[18, 186, 16, 200, 199, 37],⟨areaIndex (5,8,9),true,(145111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[173, 0, 45, 201, 173],⟨areaIndex (2,8,9),false,(168051/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[0, 185, 19, 18, 25, 189, 41],⟨areaIndex (4,5,7),true,(129607/1000000)⟩⟩, .regular ⟨.polynomial 50,[34, 189],⟨areaIndex (0,3,5),true,(140097/200000)⟩⟩,
   .regular ⟨.polynomial 51,[35, 190],⟨areaIndex (2,3,5),true,(140097/200000)⟩⟩, .regular ⟨.polynomial 0,[183, 12, 13],⟨areaIndex (0,3,7),false,(62217/200000)⟩⟩,
   .regular ⟨.polynomial 0,[184, 226, 14],⟨areaIndex (0,5,7),false,(289519/500000)⟩⟩, .regular ⟨.polynomial 37,[224, 11, 194],⟨areaIndex (0,4,5),true,(308621/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(308621/1000000)⟩, ⟨areaIndex (0,5,7),false,(289519/500000)⟩, ⟨areaIndex (0,3,7),false,(62217/200000)⟩,
   ⟨areaIndex (2,3,5),true,(140097/200000)⟩, ⟨areaIndex (0,3,5),true,(140097/200000)⟩, ⟨areaIndex (4,5,7),true,(129607/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(168051/250000)⟩, ⟨areaIndex (5,8,9),true,(145111/1000000)⟩, ⟨areaIndex (3,5,8),true,(156689/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(151359/1000000)⟩, ⟨areaIndex (0,3,8),false,(295427/500000)⟩, ⟨areaIndex (0,2,8),false,(599881/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[208, 24, 194],⟨areaIndex (2,5,7),true,(38737/125000)⟩⟩, .regular ⟨.polynomial 39,[25, 26, 192],⟨areaIndex (2,8,9),true,(193251/500000)⟩⟩,
   .regular ⟨.polynomial 40,[233, 51, 6, 213, 146],⟨areaIndex (0,3,9),true,(49787/500000)⟩⟩, .regular ⟨.polynomial 41,[6, 205, 214, 208, 30],⟨areaIndex (3,5,9),true,(110713/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[33, 12, 8, 212, 148],⟨areaIndex (0,5,8),true,(62373/500000)⟩⟩, .regular ⟨.polynomial 52,[189, 33, 34, 52, 212],⟨areaIndex (0,4,5),false,(148907/200000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 2, 228, 211, 192],⟨areaIndex (4,5,9),true,(7021/62500)⟩⟩, .regular ⟨.polynomial 53,[10, 201, 215, 23, 33],⟨areaIndex (3,5,8),true,(78581/500000)⟩⟩,
   .regular ⟨.polynomial 16,[202, 5, 199, 12, 15, 236, 18],⟨areaIndex (5,7,9),true,(148769/1000000)⟩⟩, .regular ⟨.polynomial 17,[237, 216, 206, 38, 6, 8, 153],⟨areaIndex (0,7,9),true,(8537/62500)⟩⟩,
   .regular ⟨.polynomial 44,[39, 207, 217, 238, 40, 26, 194],⟨areaIndex (2,3,7),true,(141273/1000000)⟩⟩, .regular ⟨.polynomial 45,[242, 16, 15, 221, 40, 28, 155],⟨areaIndex (0,4,7),true,(971/6250)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(971/6250)⟩, ⟨areaIndex (2,3,7),true,(141273/1000000)⟩, ⟨areaIndex (0,7,9),true,(8537/62500)⟩,
   ⟨areaIndex (5,7,9),true,(148769/1000000)⟩, ⟨areaIndex (3,5,8),true,(78581/500000)⟩, ⟨areaIndex (4,5,9),true,(7021/62500)⟩,
   ⟨areaIndex (0,4,5),false,(148907/200000)⟩, ⟨areaIndex (0,5,8),true,(62373/500000)⟩, ⟨areaIndex (3,5,9),true,(110713/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(49787/500000)⟩, ⟨areaIndex (2,8,9),true,(193251/500000)⟩, ⟨areaIndex (2,5,7),true,(38737/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 19,[243, 207, 15, 237, 41, 21, 198],⟨areaIndex (2,4,8),true,(37837/250000)⟩⟩, .regular ⟨.polynomial 24,[17, 204, 9, 27, 10, 207, 197],⟨areaIndex (3,7,8),true,(50997/500000)⟩⟩,
   .regular ⟨.polynomial 26,[242, 2, 31],⟨areaIndex (0,3,4),true,(397983/1000000)⟩⟩, .regular ⟨.polynomial 28,[243, 29, 1],⟨areaIndex (0,3,8),true,(8311/25000)⟩⟩,
   .regular ⟨.polynomial 46,[241, 11, 211],⟨areaIndex (0,4,5),true,(155373/500000)⟩⟩, .regular ⟨.polynomial 47,[12, 201, 24],⟨areaIndex (0,8,9),false,(152211/250000)⟩⟩,
   .regular ⟨.polynomial 29,[32, 8, 209],⟨areaIndex (0,8,9),true,(183519/500000)⟩⟩, .regular ⟨.polynomial 31,[8, 229, 36],⟨areaIndex (2,3,4),true,(47987/125000)⟩⟩,
   .regular ⟨.polynomial 54,[164, 228, 12],⟨areaIndex (2,3,8),false,(328419/500000)⟩⟩, .regular ⟨.polynomial 48,[10, 45, 7],⟨areaIndex (2,3,8),true,(367163/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 230, 217],⟨areaIndex (2,4,5),true,(84337/250000)⟩⟩, .support 55 ⟨areaIndex (2,5,7), areaIndex (0,5,7), areaIndex (0,2,7), (1023/1000)⟩ [22, 24] ⟨areaIndex (0,2,7),true,(16811/125000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(16811/125000)⟩, ⟨areaIndex (2,4,5),true,(84337/250000)⟩, ⟨areaIndex (2,3,8),true,(367163/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(328419/500000)⟩, ⟨areaIndex (2,3,4),true,(47987/125000)⟩, ⟨areaIndex (0,8,9),true,(183519/500000)⟩,
   ⟨areaIndex (0,8,9),false,(152211/250000)⟩, ⟨areaIndex (0,4,5),true,(155373/500000)⟩, ⟨areaIndex (0,3,8),true,(8311/25000)⟩,
   ⟨areaIndex (0,3,4),true,(397983/1000000)⟩, ⟨areaIndex (3,7,8),true,(50997/500000)⟩, ⟨areaIndex (2,4,8),true,(37837/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.support 49 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [22, 6] ⟨areaIndex (0,2,9),true,(156473/1000000)⟩, .regular ⟨.polynomial 34,[8],⟨areaIndex (0,2,5),true,(155373/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,5),false,(77013/125000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (2,3,4),false,(165663/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[214, 44, 43, 256, 2, 172],⟨areaIndex (2,5,7),false,(262301/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[215, 45, 44, 257, 4, 240, 236],⟨areaIndex (2,7,9),true,(10721/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[24, 225, 25, 255, 6, 240, 29],⟨areaIndex (2,7,8),true,(62637/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[32, 225, 45, 26, 16, 236, 48],⟨areaIndex (3,4,8),true,(77091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,2, false⟩,[216, 39, 13, 27, 6, 7],⟨areaIndex (0,2,8),true,(76007/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,2, true⟩,[15, 224, 23, 47, 44, 220],⟨areaIndex (0,2,7),false,(283439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[16, 225, 24, 48, 19, 2, 236],⟨areaIndex (3,4,7),true,(153311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[17, 226, 25, 49, 39, 27, 31],⟨areaIndex (3,5,7),true,(10561/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(10561/50000)⟩, ⟨areaIndex (3,4,7),true,(153311/1000000)⟩, ⟨areaIndex (0,2,7),false,(283439/500000)⟩,
   ⟨areaIndex (0,2,8),true,(76007/500000)⟩, ⟨areaIndex (3,4,8),true,(77091/500000)⟩, ⟨areaIndex (2,7,8),true,(62637/500000)⟩,
   ⟨areaIndex (2,7,9),true,(10721/62500)⟩, ⟨areaIndex (2,5,7),false,(262301/500000)⟩, ⟨areaIndex (2,3,4),false,(165663/250000)⟩,
   ⟨areaIndex (2,4,5),false,(77013/125000)⟩, ⟨areaIndex (0,2,5),true,(155373/500000)⟩, ⟨areaIndex (0,2,9),true,(156473/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[8, 1, 246, 25, 10, 40, 19],⟨areaIndex (0,5,7),true,(365443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[9, 2, 247, 26, 4, 21, 262],⟨areaIndex (0,7,8),true,(140257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[182, 30, 246, 16, 12, 42],⟨areaIndex (0,5,8),true,(125669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[18, 25, 8, 28, 16, 244, 234],⟨areaIndex (4,5,7),true,(65471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[11, 234, 9, 248, 229, 6],⟨areaIndex (0,2,8),false,(297677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[12, 235, 10, 249, 272, 227, 43],⟨areaIndex (0,3,8),false,(290681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 236, 11, 250, 22, 247, 7],⟨areaIndex (3,4,8),true,(155261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[14, 237, 12, 251, 46, 7],⟨areaIndex (3,5,8),true,(20203/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 238, 13, 252, 251, 35],⟨areaIndex (5,8,9),true,(149403/1000000)⟩⟩, .regular ⟨.polynomial 50,[31, 239],⟨areaIndex (0,3,5),true,(175461/250000)⟩⟩,
   .regular ⟨.polynomial 51,[32, 240],⟨areaIndex (2,3,5),true,(175461/250000)⟩⟩, .regular ⟨.polynomial 0,[233, 10, 11],⟨areaIndex (0,3,7),false,(151019/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(151019/500000)⟩, ⟨areaIndex (2,3,5),true,(175461/250000)⟩, ⟨areaIndex (0,3,5),true,(175461/250000)⟩,
   ⟨areaIndex (5,8,9),true,(149403/1000000)⟩, ⟨areaIndex (3,5,8),true,(20203/125000)⟩, ⟨areaIndex (3,4,8),true,(155261/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(290681/500000)⟩, ⟨areaIndex (0,2,8),false,(297677/500000)⟩, ⟨areaIndex (4,5,7),true,(65471/500000)⟩,
   ⟨areaIndex (0,5,8),true,(125669/1000000)⟩, ⟨areaIndex (0,7,8),true,(140257/1000000)⟩, ⟨areaIndex (0,5,7),true,(365443/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 0,[234, 276, 12],⟨areaIndex (0,5,7),false,(574481/1000000)⟩⟩, .regular ⟨.polynomial 37,[274, 10, 244],⟨areaIndex (0,4,5),true,(311669/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[258, 19, 244],⟨areaIndex (2,5,7),true,(155637/500000)⟩⟩, .regular ⟨.polynomial 39,[20, 21, 242],⟨areaIndex (2,8,9),true,(38981/100000)⟩⟩,
   .regular ⟨.polynomial 40,[283, 48, 6, 263, 196],⟨areaIndex (0,3,9),true,(100153/1000000)⟩⟩, .regular ⟨.polynomial 41,[6, 255, 264, 258, 25],⟨areaIndex (3,5,9),true,(1743/15625)⟩⟩,
   .regular ⟨.polynomial 42,[28, 10, 8, 262, 198],⟨areaIndex (0,5,8),true,(127337/1000000)⟩⟩, .regular ⟨.polynomial 52,[239, 28, 29, 48, 262],⟨areaIndex (0,4,5),false,(29191/40000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 2, 278, 261, 242],⟨areaIndex (4,5,9),true,(56509/500000)⟩⟩, .regular ⟨.polynomial 53,[10, 251, 265, 21, 28],⟨areaIndex (3,5,8),true,(32373/200000)⟩⟩,
   .regular ⟨.polynomial 16,[252, 5, 249, 12, 13, 286, 16],⟨areaIndex (5,7,9),true,(76097/500000)⟩⟩, .regular ⟨.polynomial 17,[287, 266, 256, 33, 6, 8, 203],⟨areaIndex (0,7,9),true,(68697/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(68697/500000)⟩, ⟨areaIndex (5,7,9),true,(76097/500000)⟩, ⟨areaIndex (3,5,8),true,(32373/200000)⟩,
   ⟨areaIndex (4,5,9),true,(56509/500000)⟩, ⟨areaIndex (0,4,5),false,(29191/40000)⟩, ⟨areaIndex (0,5,8),true,(127337/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(1743/15625)⟩, ⟨areaIndex (0,3,9),true,(100153/1000000)⟩, ⟨areaIndex (2,8,9),true,(38981/100000)⟩,
   ⟨areaIndex (2,5,7),true,(155637/500000)⟩, ⟨areaIndex (0,4,5),true,(311669/1000000)⟩, ⟨areaIndex (0,5,7),false,(574481/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 44,[34, 257, 267, 288, 35, 24, 244],⟨areaIndex (2,3,7),true,(8997/62500)⟩⟩, .regular ⟨.polynomial 45,[292, 21, 15, 271, 35, 26, 205],⟨areaIndex (0,4,7),true,(15783/100000)⟩⟩,
   .regular ⟨.polynomial 19,[293, 257, 15, 287, 36, 19, 248],⟨areaIndex (2,4,8),true,(15363/100000)⟩⟩, .regular ⟨.polynomial 24,[17, 254, 9, 25, 10, 257, 247],⟨areaIndex (3,7,8),true,(102687/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[292, 2, 29],⟨areaIndex (0,3,4),true,(404141/1000000)⟩⟩, .regular ⟨.polynomial 28,[293, 27, 1],⟨areaIndex (0,3,8),true,(41993/125000)⟩⟩,
   .regular ⟨.polynomial 46,[291, 11, 261],⟨areaIndex (0,4,5),true,(313337/1000000)⟩⟩, .regular ⟨.polynomial 47,[12, 251, 22],⟨areaIndex (0,8,9),false,(601961/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[30, 8, 259],⟨areaIndex (0,8,9),true,(370651/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 279, 34],⟨areaIndex (2,3,4),true,(390263/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 39, 6],⟨areaIndex (2,3,8),true,(371913/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 279, 266],⟨areaIndex (2,4,5),true,(33963/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(33963/100000)⟩, ⟨areaIndex (2,3,8),true,(371913/1000000)⟩, ⟨areaIndex (2,3,4),true,(390263/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(370651/1000000)⟩, ⟨areaIndex (0,8,9),false,(601961/1000000)⟩, ⟨areaIndex (0,4,5),true,(313337/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(41993/125000)⟩, ⟨areaIndex (0,3,4),true,(404141/1000000)⟩, ⟨areaIndex (3,7,8),true,(102687/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(15363/100000)⟩, ⟨areaIndex (0,4,7),true,(15783/100000)⟩, ⟨areaIndex (2,3,7),true,(8997/62500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.support 55 ⟨areaIndex (2,5,7), areaIndex (0,5,7), areaIndex (0,2,7), (1023/1000)⟩ [21, 23] ⟨areaIndex (0,2,7),true,(136473/1000000)⟩, .support 49 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [21, 5] ⟨areaIndex (0,2,9),true,(32087/200000)⟩,
   .regular ⟨.polynomial 34,[7],⟨areaIndex (0,2,5),true,(313337/1000000)⟩⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (2,4,5),false,(609737/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4],⟨areaIndex (2,3,4),false,(66037/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[263, 41, 40, 305, 2, 221],⟨areaIndex (2,5,7),false,(16177/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[264, 42, 41, 306, 4, 289, 285],⟨areaIndex (2,7,9),true,(86409/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[37, 15, 41, 307, 12, 284, 274],⟨areaIndex (4,5,7),true,(65959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[24, 275, 25, 305, 7, 290, 29],⟨areaIndex (2,7,8),true,(31589/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[32, 275, 43, 26, 16, 286, 46],⟨areaIndex (3,4,8),true,(156737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,2, false⟩,[266, 37, 13, 27, 7, 8],⟨areaIndex (0,2,8),true,(7771/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,2, true⟩,[15, 274, 23, 45, 42, 270],⟨areaIndex (0,2,7),false,(282133/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(282133/500000)⟩, ⟨areaIndex (0,2,8),true,(7771/50000)⟩, ⟨areaIndex (3,4,8),true,(156737/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(31589/250000)⟩, ⟨areaIndex (4,5,7),true,(65959/500000)⟩, ⟨areaIndex (2,7,9),true,(86409/500000)⟩,
   ⟨areaIndex (2,5,7),false,(16177/31250)⟩, ⟨areaIndex (2,3,4),false,(66037/100000)⟩, ⟨areaIndex (2,4,5),false,(609737/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(313337/1000000)⟩, ⟨areaIndex (0,2,9),true,(32087/200000)⟩, ⟨areaIndex (0,2,7),true,(136473/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[16, 275, 24, 46, 19, 2, 286],⟨areaIndex (3,4,7),true,(155617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[17, 276, 25, 47, 39, 27, 31],⟨areaIndex (3,5,7),true,(26779/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 1, 296, 25, 11, 40, 19],⟨areaIndex (0,5,7),true,(7361/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[10, 2, 297, 26, 4, 21, 312],⟨areaIndex (0,7,8),true,(141923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[232, 30, 296, 17, 13, 42],⟨areaIndex (0,5,8),true,(63941/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[11, 283, 8, 297, 278, 5],⟨areaIndex (0,2,8),false,(148147/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[12, 284, 9, 298, 321, 276, 42],⟨areaIndex (0,3,8),false,(71969/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 285, 10, 299, 21, 296, 6],⟨areaIndex (3,4,8),true,(157653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[14, 286, 11, 300, 45, 6],⟨areaIndex (3,5,8),true,(6583/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 287, 12, 301, 300, 34],⟨areaIndex (5,8,9),true,(152021/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[30, 288],⟨areaIndex (0,3,5),true,(702537/1000000)⟩⟩, .regular ⟨.polynomial 51,[31, 289],⟨areaIndex (2,3,5),true,(702537/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(702537/1000000)⟩, ⟨areaIndex (0,3,5),true,(702537/1000000)⟩, ⟨areaIndex (5,8,9),true,(152021/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(6583/40000)⟩, ⟨areaIndex (3,4,8),true,(157653/1000000)⟩, ⟨areaIndex (0,3,8),false,(71969/125000)⟩,
   ⟨areaIndex (0,2,8),false,(148147/250000)⟩, ⟨areaIndex (0,5,8),true,(63941/500000)⟩, ⟨areaIndex (0,7,8),true,(141923/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(7361/20000)⟩, ⟨areaIndex (3,5,7),true,(26779/125000)⟩, ⟨areaIndex (3,4,7),true,(155617/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 0,[282, 9, 10],⟨areaIndex (0,3,7),false,(296419/1000000)⟩⟩, .regular ⟨.polynomial 0,[283, 325, 11],⟨areaIndex (0,5,7),false,(571469/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[323, 9, 293],⟨areaIndex (0,4,5),true,(156941/500000)⟩⟩, .regular ⟨.polynomial 38,[307, 18, 293],⟨areaIndex (2,5,7),true,(78089/250000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 21, 291],⟨areaIndex (2,8,9),true,(196087/500000)⟩⟩, .regular ⟨.polynomial 40,[332, 47, 6, 312, 245],⟨areaIndex (0,3,9),true,(50219/500000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 304, 313, 307, 25],⟨areaIndex (3,5,9),true,(22407/200000)⟩⟩, .regular ⟨.polynomial 42,[28, 10, 8, 311, 247],⟨areaIndex (0,5,8),true,(12889/100000)⟩⟩,
   .regular ⟨.polynomial 52,[288, 28, 29, 47, 311],⟨areaIndex (0,4,5),false,(360493/500000)⟩⟩, .regular ⟨.polynomial 9,[6, 2, 327, 310, 291],⟨areaIndex (4,5,9),true,(113471/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 300, 314, 20, 28],⟨areaIndex (3,5,8),true,(1647/10000)⟩⟩, .regular ⟨.polynomial 16,[301, 5, 298, 12, 13, 335, 16],⟨areaIndex (5,7,9),true,(77129/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(77129/500000)⟩, ⟨areaIndex (3,5,8),true,(1647/10000)⟩, ⟨areaIndex (4,5,9),true,(113471/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(360493/500000)⟩, ⟨areaIndex (0,5,8),true,(12889/100000)⟩, ⟨areaIndex (3,5,9),true,(22407/200000)⟩,
   ⟨areaIndex (0,3,9),true,(50219/500000)⟩, ⟨areaIndex (2,8,9),true,(196087/500000)⟩, ⟨areaIndex (2,5,7),true,(78089/250000)⟩,
   ⟨areaIndex (0,4,5),true,(156941/500000)⟩, ⟨areaIndex (0,5,7),false,(571469/1000000)⟩, ⟨areaIndex (0,3,7),false,(296419/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 17,[336, 315, 305, 33, 6, 8, 252],⟨areaIndex (0,7,9),true,(137877/1000000)⟩⟩, .regular ⟨.polynomial 44,[34, 306, 316, 337, 35, 23, 293],⟨areaIndex (2,3,7),true,(145729/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[341, 30, 15, 320, 35, 25, 254],⟨areaIndex (0,4,7),true,(19923/125000)⟩⟩, .regular ⟨.polynomial 19,[342, 306, 15, 336, 36, 19, 297],⟨areaIndex (2,4,8),true,(77507/500000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 303, 9, 24, 10, 306, 296],⟨areaIndex (3,7,8),true,(2577/25000)⟩⟩, .regular ⟨.polynomial 26,[341, 2, 28],⟨areaIndex (0,3,4),true,(408001/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[342, 26, 1],⟨areaIndex (0,3,8),true,(338003/1000000)⟩⟩, .regular ⟨.polynomial 46,[340, 11, 310],⟨areaIndex (0,4,5),true,(31489/100000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 300, 22],⟨areaIndex (0,8,9),false,(59779/100000)⟩⟩, .regular ⟨.polynomial 29,[29, 8, 308],⟨areaIndex (0,8,9),true,(233/625)⟩⟩,
   .regular ⟨.polynomial 31,[8, 328, 33],⟨areaIndex (2,3,4),true,(197173/500000)⟩⟩, .regular ⟨.polynomial 48,[9, 38, 6],⟨areaIndex (2,3,8),true,(75033/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(75033/200000)⟩, ⟨areaIndex (2,3,4),true,(197173/500000)⟩, ⟨areaIndex (0,8,9),true,(233/625)⟩,
   ⟨areaIndex (0,8,9),false,(59779/100000)⟩, ⟨areaIndex (0,4,5),true,(31489/100000)⟩, ⟨areaIndex (0,3,8),true,(338003/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(408001/1000000)⟩, ⟨areaIndex (3,7,8),true,(2577/25000)⟩, ⟨areaIndex (2,4,8),true,(77507/500000)⟩,
   ⟨areaIndex (0,4,7),true,(19923/125000)⟩, ⟨areaIndex (2,3,7),true,(145729/1000000)⟩, ⟨areaIndex (0,7,9),true,(137877/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 32,[8, 328, 315],⟨areaIndex (2,4,5),true,(170507/500000)⟩⟩, .regular ⟨.polynomial 56,[21, 301, 13],⟨areaIndex (2,7,9),false,(443701/1000000)⟩⟩,
   .support 55 ⟨areaIndex (2,5,7), areaIndex (0,5,7), areaIndex (0,2,7), (1023/1000)⟩ [22, 24] ⟨areaIndex (0,2,7),true,(137867/1000000)⟩, .support 49 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [22, 6] ⟨areaIndex (0,2,9),true,(163007/1000000)⟩,
   .regular ⟨.polynomial 34,[8],⟨areaIndex (0,2,5),true,(31489/100000)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,5),false,(302827/500000)⟩⟩,
   .regular ⟨.polynomial 36,[5],⟨areaIndex (2,3,4),false,(329493/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[313, 41, 40, 355, 2, 271],⟨areaIndex (2,5,7),false,(256551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[314, 42, 41, 356, 4, 339, 335],⟨areaIndex (2,7,9),true,(43419/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[38, 16, 41, 357, 13, 334, 324],⟨areaIndex (4,5,7),true,(66363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[25, 325, 26, 355, 7, 340, 30],⟨areaIndex (2,7,8),true,(63541/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[33, 325, 43, 27, 17, 336, 46],⟨areaIndex (3,4,8),true,(31677/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(31677/200000)⟩, ⟨areaIndex (2,7,8),true,(63541/500000)⟩, ⟨areaIndex (4,5,7),true,(66363/500000)⟩,
   ⟨areaIndex (2,7,9),true,(43419/250000)⟩, ⟨areaIndex (2,5,7),false,(256551/500000)⟩, ⟨areaIndex (2,3,4),false,(329493/500000)⟩,
   ⟨areaIndex (2,4,5),false,(302827/500000)⟩, ⟨areaIndex (0,2,5),true,(31489/100000)⟩, ⟨areaIndex (0,2,9),true,(163007/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(137867/1000000)⟩, ⟨areaIndex (2,7,9),false,(443701/1000000)⟩, ⟨areaIndex (2,4,5),true,(170507/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,0,2, false⟩,[316, 38, 14, 28, 7, 8],⟨areaIndex (0,2,8),true,(78753/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,2, true⟩,[16, 324, 24, 45, 43, 320],⟨areaIndex (0,2,7),false,(562643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[17, 325, 25, 46, 20, 2, 336],⟨areaIndex (3,4,7),true,(78543/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[18, 326, 26, 47, 40, 28, 32],⟨areaIndex (3,5,7),true,(13503/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 1, 346, 26, 11, 41, 20],⟨areaIndex (0,5,7),true,(369597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[10, 2, 347, 27, 4, 22, 362],⟨areaIndex (0,7,8),true,(17869/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[282, 31, 346, 18, 13, 43],⟨areaIndex (0,5,8),true,(25843/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[11, 333, 8, 347, 328, 5],⟨areaIndex (0,2,8),false,(295373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[12, 334, 9, 348, 371, 326, 43],⟨areaIndex (0,3,8),false,(14301/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[13, 335, 10, 349, 321, 19],⟨areaIndex (2,8,9),false,(330373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 336, 11, 350, 23, 347, 7],⟨areaIndex (3,4,8),true,(79617/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[15, 337, 12, 351, 47, 7],⟨areaIndex (3,5,8),true,(83247/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(83247/500000)⟩, ⟨areaIndex (3,4,8),true,(79617/500000)⟩, ⟨areaIndex (2,8,9),false,(330373/500000)⟩,
   ⟨areaIndex (0,3,8),false,(14301/25000)⟩, ⟨areaIndex (0,2,8),false,(295373/500000)⟩, ⟨areaIndex (0,5,8),true,(25843/200000)⟩,
   ⟨areaIndex (0,7,8),true,(17869/125000)⟩, ⟨areaIndex (0,5,7),true,(369597/1000000)⟩, ⟨areaIndex (3,5,7),true,(13503/62500)⟩,
   ⟨areaIndex (3,4,7),true,(78543/500000)⟩, ⟨areaIndex (0,2,7),false,(562643/1000000)⟩, ⟨areaIndex (0,2,8),true,(78753/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[16, 338, 13, 352, 351, 36],⟨areaIndex (5,8,9),true,(153747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,9, true⟩,[3, 336, 16, 14, 3],⟨areaIndex (2,7,9),false,(55083/125000)⟩⟩,
   .regular ⟨.polynomial 50,[33, 340],⟨areaIndex (0,3,5),true,(70293/100000)⟩⟩, .regular ⟨.polynomial 51,[34, 341],⟨areaIndex (2,3,5),true,(70293/100000)⟩⟩,
   .regular ⟨.polynomial 0,[334, 11, 12],⟨areaIndex (0,3,7),false,(4579/15625)⟩⟩, .regular ⟨.polynomial 0,[335, 377, 13],⟨areaIndex (0,5,7),false,(569653/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[375, 11, 345],⟨areaIndex (0,4,5),true,(63043/200000)⟩⟩, .regular ⟨.polynomial 38,[359, 20, 345],⟨areaIndex (2,5,7),true,(156541/500000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 23, 343],⟨areaIndex (2,8,9),true,(196879/500000)⟩⟩, .regular ⟨.polynomial 40,[384, 50, 6, 364, 297],⟨areaIndex (0,3,9),true,(100601/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 356, 365, 359, 27],⟨areaIndex (3,5,9),true,(56163/500000)⟩⟩, .regular ⟨.polynomial 42,[30, 11, 8, 363, 299],⟨areaIndex (0,5,8),true,(64939/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(64939/500000)⟩, ⟨areaIndex (3,5,9),true,(56163/500000)⟩, ⟨areaIndex (0,3,9),true,(100601/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(196879/500000)⟩, ⟨areaIndex (2,5,7),true,(156541/500000)⟩, ⟨areaIndex (0,4,5),true,(63043/200000)⟩,
   ⟨areaIndex (0,5,7),false,(569653/1000000)⟩, ⟨areaIndex (0,3,7),false,(4579/15625)⟩, ⟨areaIndex (2,3,5),true,(70293/100000)⟩,
   ⟨areaIndex (0,3,5),true,(70293/100000)⟩, ⟨areaIndex (2,7,9),false,(55083/125000)⟩, ⟨areaIndex (5,8,9),true,(153747/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 52,[340, 30, 31, 50, 363],⟨areaIndex (0,4,5),false,(357679/500000)⟩⟩, .regular ⟨.polynomial 9,[6, 2, 379, 362, 343],⟨areaIndex (4,5,9),true,(56873/500000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 352, 366, 22, 30],⟨areaIndex (3,5,8),true,(33313/200000)⟩⟩, .regular ⟨.polynomial 16,[353, 5, 350, 12, 14, 387, 18],⟨areaIndex (5,7,9),true,(15563/100000)⟩⟩,
   .regular ⟨.polynomial 17,[388, 367, 357, 35, 6, 8, 304],⟨areaIndex (0,7,9),true,(138173/1000000)⟩⟩, .regular ⟨.polynomial 44,[36, 358, 368, 389, 37, 25, 345],⟨areaIndex (2,3,7),true,(146857/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[393, 32, 15, 372, 37, 27, 306],⟨areaIndex (0,4,7),true,(80203/500000)⟩⟩, .regular ⟨.polynomial 19,[394, 358, 15, 388, 38, 20, 349],⟨areaIndex (2,4,8),true,(155901/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 355, 9, 26, 10, 358, 348],⟨areaIndex (3,7,8),true,(103317/1000000)⟩⟩, .regular ⟨.polynomial 26,[393, 2, 30],⟨areaIndex (0,3,4),true,(102623/250000)⟩⟩,
   .regular ⟨.polynomial 28,[394, 28, 1],⟨areaIndex (0,3,8),true,(339269/1000000)⟩⟩, .regular ⟨.polynomial 46,[392, 11, 362],⟨areaIndex (0,4,5),true,(157939/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(157939/500000)⟩, ⟨areaIndex (0,3,8),true,(339269/1000000)⟩, ⟨areaIndex (0,3,4),true,(102623/250000)⟩,
   ⟨areaIndex (3,7,8),true,(103317/1000000)⟩, ⟨areaIndex (2,4,8),true,(155901/1000000)⟩, ⟨areaIndex (0,4,7),true,(80203/500000)⟩,
   ⟨areaIndex (2,3,7),true,(146857/1000000)⟩, ⟨areaIndex (0,7,9),true,(138173/1000000)⟩, ⟨areaIndex (5,7,9),true,(15563/100000)⟩,
   ⟨areaIndex (3,5,8),true,(33313/200000)⟩, ⟨areaIndex (4,5,9),true,(56873/500000)⟩, ⟨areaIndex (0,4,5),false,(357679/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 57,[31, 352, 8],⟨areaIndex (0,7,9),false,(176737/500000)⟩⟩, .regular ⟨.polynomial 47,[13, 353, 24],⟨areaIndex (0,8,9),false,(148769/250000)⟩⟩,
   .regular ⟨.polynomial 29,[32, 9, 361],⟨areaIndex (0,8,9),true,(2993/8000)⟩⟩, .regular ⟨.polynomial 31,[9, 381, 36],⟨areaIndex (2,3,4),true,(396943/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 41, 7],⟨areaIndex (2,3,8),true,(47157/125000)⟩⟩, .regular ⟨.polynomial 32,[9, 381, 368],⟨areaIndex (2,4,5),true,(341901/1000000)⟩⟩,
   .support 55 ⟨areaIndex (2,5,7), areaIndex (0,5,7), areaIndex (0,2,7), (1023/1000)⟩ [22, 24] ⟨areaIndex (0,2,7),true,(138743/1000000)⟩, .support 49 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [22, 5] ⟨areaIndex (0,2,9),true,(16471/100000)⟩,
   .regular ⟨.polynomial 34,[8],⟨areaIndex (0,2,5),true,(157939/500000)⟩⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (2,4,5),false,(603057/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4],⟨areaIndex (2,3,4),false,(658099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[365, 43, 42, 407, 2, 323],⟨areaIndex (2,5,7),false,(255167/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(255167/500000)⟩, ⟨areaIndex (2,3,4),false,(658099/1000000)⟩, ⟨areaIndex (2,4,5),false,(603057/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(157939/500000)⟩, ⟨areaIndex (0,2,9),true,(16471/100000)⟩, ⟨areaIndex (0,2,7),true,(138743/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(341901/1000000)⟩, ⟨areaIndex (2,3,8),true,(47157/125000)⟩, ⟨areaIndex (2,3,4),true,(396943/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(2993/8000)⟩, ⟨areaIndex (0,8,9),false,(148769/250000)⟩, ⟨areaIndex (0,7,9),false,(176737/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[366, 44, 43, 408, 4, 391, 387],⟨areaIndex (2,7,9),true,(1089/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[40, 16, 43, 409, 13, 386, 376],⟨areaIndex (4,5,7),true,(66627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[25, 377, 26, 407, 7, 392, 30],⟨areaIndex (2,7,8),true,(63779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[33, 377, 45, 27, 17, 388, 48],⟨areaIndex (3,4,8),true,(39861/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,2, false⟩,[368, 39, 13, 28, 7, 8],⟨areaIndex (0,2,8),true,(39709/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,2, true⟩,[15, 376, 24, 47, 45, 372],⟨areaIndex (0,2,7),false,(112313/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[16, 377, 25, 48, 20, 2, 388],⟨areaIndex (3,4,7),true,(79023/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[17, 378, 26, 49, 40, 28, 32],⟨areaIndex (3,5,7),true,(217221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 1, 398, 26, 11, 41, 20],⟨areaIndex (0,5,7),true,(185287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[10, 2, 399, 27, 4, 22, 414],⟨areaIndex (0,7,8),true,(35903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[334, 31, 398, 17, 13, 43],⟨areaIndex (0,5,8),true,(32521/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[11, 385, 8, 399, 380, 5],⟨areaIndex (0,2,8),false,(117919/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(117919/200000)⟩, ⟨areaIndex (0,5,8),true,(32521/250000)⟩, ⟨areaIndex (0,7,8),true,(35903/250000)⟩,
   ⟨areaIndex (0,5,7),true,(185287/500000)⟩, ⟨areaIndex (3,5,7),true,(217221/1000000)⟩, ⟨areaIndex (3,4,7),true,(79023/500000)⟩,
   ⟨areaIndex (0,2,7),false,(112313/200000)⟩, ⟨areaIndex (0,2,8),true,(39709/250000)⟩, ⟨areaIndex (3,4,8),true,(39861/250000)⟩,
   ⟨areaIndex (2,7,8),true,(63779/500000)⟩, ⟨areaIndex (4,5,7),true,(66627/500000)⟩, ⟨areaIndex (2,7,9),true,(1089/6250)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[12, 386, 9, 400, 423, 378, 43],⟨areaIndex (0,3,8),false,(142441/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[13, 387, 10, 401, 17, 377, 24],⟨areaIndex (0,8,9),false,(592843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[14, 388, 11, 402, 374, 48],⟨areaIndex (2,8,9),false,(658839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 389, 12, 403, 23, 400, 8],⟨areaIndex (3,4,8),true,(80121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[16, 390, 13, 404, 48, 8],⟨areaIndex (3,5,8),true,(83841/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[17, 391, 14, 405, 404, 37],⟨areaIndex (5,8,9),true,(154831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,9, true⟩,[3, 389, 17, 15, 3],⟨areaIndex (2,7,9),false,(438281/1000000)⟩⟩, .regular ⟨.polynomial 50,[34, 393],⟨areaIndex (0,3,5),true,(703167/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[35, 394],⟨areaIndex (2,3,5),true,(703167/1000000)⟩⟩, .regular ⟨.polynomial 0,[387, 12, 13],⟨areaIndex (0,3,7),false,(145453/500000)⟩⟩,
   .regular ⟨.polynomial 0,[388, 430, 14],⟨areaIndex (0,5,7),false,(3553/6250)⟩⟩, .regular ⟨.polynomial 37,[428, 12, 398],⟨areaIndex (0,4,5),true,(79021/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(79021/250000)⟩, ⟨areaIndex (0,5,7),false,(3553/6250)⟩, ⟨areaIndex (0,3,7),false,(145453/500000)⟩,
   ⟨areaIndex (2,3,5),true,(703167/1000000)⟩, ⟨areaIndex (0,3,5),true,(703167/1000000)⟩, ⟨areaIndex (2,7,9),false,(438281/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(154831/1000000)⟩, ⟨areaIndex (3,5,8),true,(83841/500000)⟩, ⟨areaIndex (3,4,8),true,(80121/500000)⟩,
   ⟨areaIndex (2,8,9),false,(658839/1000000)⟩, ⟨areaIndex (0,8,9),false,(592843/1000000)⟩, ⟨areaIndex (0,3,8),false,(142441/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 38,[412, 21, 398],⟨areaIndex (2,5,7),true,(156779/500000)⟩⟩, .regular ⟨.polynomial 39,[22, 24, 396],⟨areaIndex (2,8,9),true,(197399/500000)⟩⟩,
   .regular ⟨.polynomial 40,[437, 51, 6, 417, 350],⟨areaIndex (0,3,9),true,(1007/10000)⟩⟩, .regular ⟨.polynomial 41,[6, 409, 418, 412, 28],⟨areaIndex (3,5,9),true,(112511/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[31, 11, 8, 416, 352],⟨areaIndex (0,5,8),true,(130497/1000000)⟩⟩, .regular ⟨.polynomial 52,[393, 31, 32, 51, 416],⟨areaIndex (0,4,5),false,(711783/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 2, 432, 415, 396],⟨areaIndex (4,5,9),true,(113923/1000000)⟩⟩, .regular ⟨.polynomial 53,[10, 405, 419, 23, 31],⟨areaIndex (3,5,8),true,(6709/40000)⟩⟩,
   .regular ⟨.polynomial 16,[406, 5, 403, 12, 14, 440, 19],⟨areaIndex (5,7,9),true,(156483/1000000)⟩⟩, .regular ⟨.polynomial 17,[441, 420, 410, 36, 6, 8, 357],⟨areaIndex (0,7,9),true,(138361/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[37, 411, 421, 442, 38, 26, 398],⟨areaIndex (2,3,7),true,(369/2500)⟩⟩, .regular ⟨.polynomial 45,[446, 33, 15, 425, 38, 28, 359],⟨areaIndex (0,4,7),true,(16107/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(16107/100000)⟩, ⟨areaIndex (2,3,7),true,(369/2500)⟩, ⟨areaIndex (0,7,9),true,(138361/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(156483/1000000)⟩, ⟨areaIndex (3,5,8),true,(6709/40000)⟩, ⟨areaIndex (4,5,9),true,(113923/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(711783/1000000)⟩, ⟨areaIndex (0,5,8),true,(130497/1000000)⟩, ⟨areaIndex (3,5,9),true,(112511/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(1007/10000)⟩, ⟨areaIndex (2,8,9),true,(197399/500000)⟩, ⟨areaIndex (2,5,7),true,(156779/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 19,[447, 411, 15, 441, 39, 20, 402],⟨areaIndex (2,4,8),true,(39117/250000)⟩⟩, .regular ⟨.polynomial 24,[17, 408, 9, 27, 10, 411, 401],⟨areaIndex (3,7,8),true,(25867/250000)⟩⟩,
   .regular ⟨.polynomial 26,[446, 2, 31],⟨areaIndex (0,3,4),true,(103029/250000)⟩⟩, .regular ⟨.polynomial 28,[447, 29, 1],⟨areaIndex (0,3,8),true,(4251/12500)⟩⟩,
   .regular ⟨.polynomial 46,[445, 11, 415],⟨areaIndex (0,4,5),true,(316497/1000000)⟩⟩, .regular ⟨.polynomial 57,[32, 405, 8],⟨areaIndex (0,7,9),false,(87911/250000)⟩⟩,
   .regular ⟨.polynomial 29,[32, 8, 413],⟨areaIndex (0,8,9),true,(374973/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 433, 36],⟨areaIndex (2,3,4),true,(199323/500000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 41, 6],⟨areaIndex (2,3,8),true,(189313/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 433, 420],⟨areaIndex (2,4,5),true,(85617/250000)⟩⟩,
   .support 55 ⟨areaIndex (2,5,7), areaIndex (0,5,7), areaIndex (0,2,7), (1023/1000)⟩ [21, 23] ⟨areaIndex (0,2,7),true,(69657/500000)⟩, .support 49 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [21, 33] ⟨areaIndex (0,2,9),true,(83003/500000)⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(83003/500000)⟩, ⟨areaIndex (0,2,7),true,(69657/500000)⟩, ⟨areaIndex (2,4,5),true,(85617/250000)⟩,
   ⟨areaIndex (2,3,8),true,(189313/500000)⟩, ⟨areaIndex (2,3,4),true,(199323/500000)⟩, ⟨areaIndex (0,8,9),true,(374973/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(87911/250000)⟩, ⟨areaIndex (0,4,5),true,(316497/1000000)⟩, ⟨areaIndex (0,3,8),true,(4251/12500)⟩,
   ⟨areaIndex (0,3,4),true,(103029/250000)⟩, ⟨areaIndex (3,7,8),true,(25867/250000)⟩, ⟨areaIndex (2,4,8),true,(39117/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 34,[7],⟨areaIndex (0,2,5),true,(316497/1000000)⟩⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (2,4,5),false,(300677/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4],⟨areaIndex (2,3,4),false,(164383/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[417, 43, 42, 459, 2, 375],⟨areaIndex (2,5,7),false,(127137/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[418, 44, 43, 460, 4, 443, 439],⟨areaIndex (2,7,9),true,(2729/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[40, 15, 43, 461, 12, 438, 428],⟨areaIndex (4,5,7),true,(66793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[24, 429, 25, 459, 7, 444, 29],⟨areaIndex (2,7,8),true,(31967/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,2, false⟩,[419, 37, 12, 26, 6, 7],⟨areaIndex (0,2,8),true,(79857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,2, true⟩,[42, 427, 22, 46, 44, 423],⟨areaIndex (0,2,7),false,(112153/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[43, 428, 23, 47, 18, 41, 439],⟨areaIndex (3,4,7),true,(158753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[44, 429, 24, 48, 38, 26, 30],⟨areaIndex (3,5,7),true,(109027/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[8, 1, 449, 24, 10, 39, 18],⟨areaIndex (0,5,7),true,(185593/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(185593/500000)⟩, ⟨areaIndex (3,5,7),true,(109027/500000)⟩, ⟨areaIndex (3,4,7),true,(158753/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(112153/200000)⟩, ⟨areaIndex (0,2,8),true,(79857/500000)⟩, ⟨areaIndex (2,7,8),true,(31967/250000)⟩,
   ⟨areaIndex (4,5,7),true,(66793/500000)⟩, ⟨areaIndex (2,7,9),true,(2729/15625)⟩, ⟨areaIndex (2,5,7),false,(127137/250000)⟩,
   ⟨areaIndex (2,3,4),false,(164383/250000)⟩, ⟨areaIndex (2,4,5),false,(300677/500000)⟩, ⟨areaIndex (0,2,5),true,(316497/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[9, 2, 450, 25, 4, 20, 465],⟨areaIndex (0,7,8),true,(144053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[385, 29, 449, 16, 12, 41],⟨areaIndex (0,5,8),true,(130627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[10, 436, 7, 450, 431, 5],⟨areaIndex (0,2,8),false,(588827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[11, 437, 8, 451, 474, 429, 41],⟨areaIndex (0,3,8),false,(113657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[12, 438, 9, 452, 16, 428, 22],⟨areaIndex (0,8,9),false,(591267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[13, 439, 10, 453, 425, 46],⟨areaIndex (2,8,9),false,(8219/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 440, 11, 454, 22, 451, 8],⟨areaIndex (3,4,8),true,(160919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[15, 441, 12, 455, 46, 8],⟨areaIndex (3,5,8),true,(84233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[16, 442, 13, 456, 455, 35],⟨areaIndex (5,8,9),true,(15553/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,9, true⟩,[3, 440, 16, 14, 3],⟨areaIndex (2,7,9),false,(109163/250000)⟩⟩,
   .regular ⟨.polynomial 50,[32, 444],⟨areaIndex (0,3,5),true,(351659/500000)⟩⟩, .regular ⟨.polynomial 51,[33, 445],⟨areaIndex (2,3,5),true,(351659/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(351659/500000)⟩, ⟨areaIndex (0,3,5),true,(351659/500000)⟩, ⟨areaIndex (2,7,9),false,(109163/250000)⟩,
   ⟨areaIndex (5,8,9),true,(15553/100000)⟩, ⟨areaIndex (3,5,8),true,(84233/500000)⟩, ⟨areaIndex (3,4,8),true,(160919/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(8219/12500)⟩, ⟨areaIndex (0,8,9),false,(591267/1000000)⟩, ⟨areaIndex (0,3,8),false,(113657/200000)⟩,
   ⟨areaIndex (0,2,8),false,(588827/1000000)⟩, ⟨areaIndex (0,5,8),true,(130627/1000000)⟩, ⟨areaIndex (0,7,8),true,(144053/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 0,[438, 12, 13],⟨areaIndex (0,3,7),false,(289461/1000000)⟩⟩, .regular ⟨.polynomial 0,[439, 481, 14],⟨areaIndex (0,5,7),false,(567647/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[479, 12, 449],⟨areaIndex (0,4,5),true,(316627/1000000)⟩⟩, .regular ⟨.polynomial 38,[463, 20, 449],⟨areaIndex (2,5,7),true,(78467/250000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 23, 447],⟨areaIndex (2,8,9),true,(98881/250000)⟩⟩, .regular ⟨.polynomial 40,[488, 49, 6, 468, 401],⟨areaIndex (0,3,9),true,(50381/500000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 460, 469, 463, 27],⟨areaIndex (3,5,9),true,(112629/1000000)⟩⟩, .regular ⟨.polynomial 42,[30, 11, 8, 467, 403],⟨areaIndex (0,5,8),true,(130901/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[444, 30, 31, 49, 467],⟨areaIndex (0,4,5),false,(177361/250000)⟩⟩, .regular ⟨.polynomial 9,[6, 2, 483, 466, 447],⟨areaIndex (4,5,9),true,(22807/200000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 456, 470, 23, 30],⟨areaIndex (3,5,8),true,(84247/500000)⟩⟩, .regular ⟨.polynomial 16,[457, 5, 454, 12, 14, 491, 19],⟨areaIndex (5,7,9),true,(1963/12500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(1963/12500)⟩, ⟨areaIndex (3,5,8),true,(84247/500000)⟩, ⟨areaIndex (4,5,9),true,(22807/200000)⟩,
   ⟨areaIndex (0,4,5),false,(177361/250000)⟩, ⟨areaIndex (0,5,8),true,(130901/1000000)⟩, ⟨areaIndex (3,5,9),true,(112629/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(50381/500000)⟩, ⟨areaIndex (2,8,9),true,(98881/250000)⟩, ⟨areaIndex (2,5,7),true,(78467/250000)⟩,
   ⟨areaIndex (0,4,5),true,(316627/1000000)⟩, ⟨areaIndex (0,5,7),false,(567647/1000000)⟩, ⟨areaIndex (0,3,7),false,(289461/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 17,[492, 471, 461, 35, 6, 8, 408],⟨areaIndex (0,7,9),true,(1731/12500)⟩⟩, .regular ⟨.polynomial 44,[36, 462, 472, 493, 37, 26, 449],⟨areaIndex (2,3,7),true,(9259/62500)⟩⟩,
   .regular ⟨.polynomial 45,[497, 32, 15, 476, 37, 28, 410],⟨areaIndex (0,4,7),true,(6461/40000)⟩⟩, .regular ⟨.polynomial 19,[498, 462, 15, 492, 38, 20, 453],⟨areaIndex (2,4,8),true,(3921/25000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 459, 9, 27, 10, 462, 452],⟨areaIndex (3,7,8),true,(51783/500000)⟩⟩, .regular ⟨.polynomial 26,[497, 2, 31],⟨areaIndex (0,3,4),true,(206639/500000)⟩⟩,
   .regular ⟨.polynomial 28,[498, 29, 1],⟨areaIndex (0,3,8),true,(340619/1000000)⟩⟩, .regular ⟨.polynomial 46,[496, 11, 466],⟨areaIndex (0,4,5),true,(316901/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[32, 456, 8],⟨areaIndex (0,7,9),false,(14019/40000)⟩⟩, .regular ⟨.polynomial 29,[32, 8, 464],⟨areaIndex (0,8,9),true,(375533/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 484, 36],⟨areaIndex (2,3,4),true,(399897/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 40, 6],⟨areaIndex (2,3,8),true,(189789/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(189789/500000)⟩, ⟨areaIndex (2,3,4),true,(399897/1000000)⟩, ⟨areaIndex (0,8,9),true,(375533/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(14019/40000)⟩, ⟨areaIndex (0,4,5),true,(316901/1000000)⟩, ⟨areaIndex (0,3,8),true,(340619/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(206639/500000)⟩, ⟨areaIndex (3,7,8),true,(51783/500000)⟩, ⟨areaIndex (2,4,8),true,(3921/25000)⟩,
   ⟨areaIndex (0,4,7),true,(6461/40000)⟩, ⟨areaIndex (2,3,7),true,(9259/62500)⟩, ⟨areaIndex (0,7,9),true,(1731/12500)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 32,[8, 484, 471],⟨areaIndex (2,4,5),true,(8571/25000)⟩⟩, .support 55 ⟨areaIndex (2,5,7), areaIndex (0,5,7), areaIndex (0,2,7), (1023/1000)⟩ [21, 23] ⟨areaIndex (0,2,7),true,(139707/1000000)⟩,
   .support 49 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [21, 33] ⟨areaIndex (0,2,9),true,(166921/1000000)⟩, .regular ⟨.polynomial 34,[7],⟨areaIndex (0,2,5),true,(316901/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5],⟨areaIndex (2,4,5),false,(600103/1000000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (2,3,4),false,(16429/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[468, 43, 42, 510, 2, 426],⟨areaIndex (2,5,7),false,(63411/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[469, 44, 43, 511, 4, 494, 490],⟨areaIndex (2,7,9),true,(21869/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[40, 15, 43, 512, 12, 489, 479],⟨areaIndex (4,5,7),true,(33451/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[24, 480, 25, 510, 7, 495, 29],⟨areaIndex (2,7,8),true,(32019/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,2, false⟩,[470, 37, 12, 26, 6, 7],⟨areaIndex (0,2,8),true,(160301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,2, true⟩,[42, 478, 22, 46, 44, 474],⟨areaIndex (0,2,7),false,(560209/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(560209/1000000)⟩, ⟨areaIndex (0,2,8),true,(160301/1000000)⟩, ⟨areaIndex (2,7,8),true,(32019/250000)⟩,
   ⟨areaIndex (4,5,7),true,(33451/250000)⟩, ⟨areaIndex (2,7,9),true,(21869/125000)⟩, ⟨areaIndex (2,5,7),false,(63411/125000)⟩,
   ⟨areaIndex (2,3,4),false,(16429/25000)⟩, ⟨areaIndex (2,4,5),false,(600103/1000000)⟩, ⟨areaIndex (0,2,5),true,(316901/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(166921/1000000)⟩, ⟨areaIndex (0,2,7),true,(139707/1000000)⟩, ⟨areaIndex (2,4,5),true,(8571/25000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[43, 479, 23, 47, 18, 41, 490],⟨areaIndex (3,4,7),true,(159283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[44, 480, 24, 48, 38, 26, 30],⟨areaIndex (3,5,7),true,(109311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[8, 1, 500, 24, 10, 39, 18],⟨areaIndex (0,5,7),true,(74317/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[9, 2, 501, 25, 4, 20, 516],⟨areaIndex (0,7,8),true,(28871/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[436, 2, 36, 26, 436],⟨areaIndex (2,3,7),false,(37451/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[437, 30, 501, 17, 13, 42],⟨areaIndex (0,5,8),true,(65493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[11, 488, 8, 502, 483, 6],⟨areaIndex (0,2,8),false,(588283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[12, 489, 9, 503, 526, 481, 42],⟨areaIndex (0,3,8),false,(2269/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[13, 490, 10, 504, 17, 480, 23],⟨areaIndex (0,8,9),false,(590171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[14, 491, 11, 505, 16, 507],⟨areaIndex (2,4,8),false,(363023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[15, 492, 12, 506, 478, 48],⟨areaIndex (2,8,9),false,(328297/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[16, 493, 13, 507, 24, 504, 10],⟨areaIndex (3,4,8),true,(80707/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(80707/500000)⟩, ⟨areaIndex (2,8,9),false,(328297/500000)⟩, ⟨areaIndex (2,4,8),false,(363023/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(590171/1000000)⟩, ⟨areaIndex (0,3,8),false,(2269/4000)⟩, ⟨areaIndex (0,2,8),false,(588283/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(65493/500000)⟩, ⟨areaIndex (2,3,7),false,(37451/100000)⟩, ⟨areaIndex (0,7,8),true,(28871/200000)⟩,
   ⟨areaIndex (0,5,7),true,(74317/200000)⟩, ⟨areaIndex (3,5,7),true,(109311/500000)⟩, ⟨areaIndex (3,4,7),true,(159283/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[17, 494, 14, 508, 48, 10],⟨areaIndex (3,5,8),true,(169017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[18, 495, 15, 509, 508, 37],⟨areaIndex (5,8,9),true,(156019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,9, true⟩,[3, 493, 18, 16, 3],⟨areaIndex (2,7,9),false,(217759/500000)⟩⟩, .regular ⟨.polynomial 50,[34, 497],⟨areaIndex (0,3,5),true,(87927/125000)⟩⟩,
   .regular ⟨.polynomial 51,[35, 498],⟨areaIndex (2,3,5),true,(87927/125000)⟩⟩, .regular ⟨.polynomial 58,[533, 38, 16],⟨areaIndex (0,3,4),true,(25863/62500)⟩⟩,
   .regular ⟨.polynomial 0,[492, 15, 16],⟨areaIndex (0,3,7),false,(144247/500000)⟩⟩, .regular ⟨.polynomial 0,[493, 535, 17],⟨areaIndex (0,5,7),false,(567079/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[494, 536, 17],⟨areaIndex (3,5,7),false,(103529/250000)⟩⟩, .regular ⟨.polynomial 37,[534, 15, 504],⟨areaIndex (0,4,5),true,(158493/500000)⟩⟩,
   .regular ⟨.polynomial 38,[518, 24, 504],⟨areaIndex (2,5,7),true,(78519/250000)⟩⟩, .regular ⟨.polynomial 39,[25, 27, 502],⟨areaIndex (2,8,9),true,(99007/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(99007/250000)⟩, ⟨areaIndex (2,5,7),true,(78519/250000)⟩, ⟨areaIndex (0,4,5),true,(158493/500000)⟩,
   ⟨areaIndex (3,5,7),false,(103529/250000)⟩, ⟨areaIndex (0,5,7),false,(567079/1000000)⟩, ⟨areaIndex (0,3,7),false,(144247/500000)⟩,
   ⟨areaIndex (0,3,4),true,(25863/62500)⟩, ⟨areaIndex (2,3,5),true,(87927/125000)⟩, ⟨areaIndex (0,3,5),true,(87927/125000)⟩,
   ⟨areaIndex (2,7,9),false,(217759/500000)⟩, ⟨areaIndex (5,8,9),true,(156019/1000000)⟩, ⟨areaIndex (3,5,8),true,(169017/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 59,[543, 2, 32, 6, 498],⟨areaIndex (0,2,4),true,(58137/250000)⟩⟩, .regular ⟨.polynomial 40,[544, 54, 9, 524, 457],⟨areaIndex (0,3,9),true,(50401/500000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 516, 525, 519, 32],⟨areaIndex (3,5,9),true,(112707/1000000)⟩⟩, .regular ⟨.polynomial 42,[35, 14, 11, 523, 459],⟨areaIndex (0,5,8),true,(65589/500000)⟩⟩,
   .regular ⟨.polynomial 52,[500, 35, 36, 54, 523],⟨areaIndex (0,4,5),false,(707743/1000000)⟩⟩, .regular ⟨.polynomial 53,[12, 511, 525, 27, 34],⟨areaIndex (3,5,8),true,(33807/200000)⟩⟩,
   .regular ⟨.polynomial 16,[512, 4, 509, 14, 16, 546, 22],⟨areaIndex (5,7,9),true,(157429/1000000)⟩⟩, .regular ⟨.polynomial 17,[547, 526, 516, 39, 5, 8, 463],⟨areaIndex (0,7,9),true,(138559/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[40, 517, 527, 548, 41, 30, 504],⟨areaIndex (2,3,7),true,(148521/1000000)⟩⟩, .regular ⟨.polynomial 45,[552, 36, 17, 531, 41, 32, 465],⟨areaIndex (0,4,7),true,(80923/500000)⟩⟩,
   .regular ⟨.polynomial 19,[553, 517, 17, 547, 42, 22, 508],⟨areaIndex (2,4,8),true,(157103/1000000)⟩⟩, .regular ⟨.polynomial 24,[19, 514, 8, 31, 9, 517, 507],⟨areaIndex (3,7,8),true,(6477/62500)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(6477/62500)⟩, ⟨areaIndex (2,4,8),true,(157103/1000000)⟩, ⟨areaIndex (0,4,7),true,(80923/500000)⟩,
   ⟨areaIndex (2,3,7),true,(148521/1000000)⟩, ⟨areaIndex (0,7,9),true,(138559/1000000)⟩, ⟨areaIndex (5,7,9),true,(157429/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(33807/200000)⟩, ⟨areaIndex (0,4,5),false,(707743/1000000)⟩, ⟨areaIndex (0,5,8),true,(65589/500000)⟩,
   ⟨areaIndex (3,5,9),true,(112707/1000000)⟩, ⟨areaIndex (0,3,9),true,(50401/500000)⟩, ⟨areaIndex (0,2,4),true,(58137/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 25,[15, 27, 20, 515, 552, 22, 33],⟨areaIndex (3,8,9),false,(442623/1000000)⟩⟩, .regular ⟨.polynomial 60,[37, 553, 32],⟨areaIndex (0,2,3),false,(841719/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[31, 551, 28],⟨areaIndex (0,2,4),false,(429153/500000)⟩⟩, .regular ⟨.polynomial 26,[555, 5, 38],⟨areaIndex (0,3,4),true,(414129/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[556, 36, 4],⟨areaIndex (0,3,8),true,(340987/1000000)⟩⟩, .regular ⟨.polynomial 46,[554, 13, 524],⟨areaIndex (0,4,5),true,(158589/500000)⟩⟩,
   .regular ⟨.polynomial 57,[39, 514, 11],⟨areaIndex (0,7,9),false,(349687/1000000)⟩⟩, .regular ⟨.polynomial 29,[39, 11, 522],⟨areaIndex (0,8,9),true,(187957/500000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 542, 43],⟨areaIndex (2,3,4),true,(100201/250000)⟩⟩, .regular ⟨.polynomial 48,[12, 47, 9],⟨areaIndex (2,3,8),true,(380229/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 542, 529],⟨areaIndex (2,4,5),true,(343103/1000000)⟩⟩, .support 55 ⟨areaIndex (2,5,7), areaIndex (0,5,7), areaIndex (0,2,7), (1023/1000)⟩ [24, 27] ⟨areaIndex (0,2,7),true,(69987/500000)⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(69987/500000)⟩, ⟨areaIndex (2,4,5),true,(343103/1000000)⟩, ⟨areaIndex (2,3,8),true,(380229/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(100201/250000)⟩, ⟨areaIndex (0,8,9),true,(187957/500000)⟩, ⟨areaIndex (0,7,9),false,(349687/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(158589/500000)⟩, ⟨areaIndex (0,3,8),true,(340987/1000000)⟩, ⟨areaIndex (0,3,4),true,(414129/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(429153/500000)⟩, ⟨areaIndex (0,2,3),false,(841719/1000000)⟩, ⟨areaIndex (3,8,9),false,(442623/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.support 49 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [24, 39] ⟨areaIndex (0,2,9),true,(83779/500000)⟩, .regular ⟨.polynomial 34,[7],⟨areaIndex (0,2,5),true,(158589/500000)⟩⟩,
   .regular ⟨.polynomial 36,[5],⟨areaIndex (2,4,5),false,(149799/250000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (2,3,4),false,(656897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[526, 50, 49, 568, 2, 484],⟨areaIndex (2,5,7),false,(126607/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[527, 51, 50, 569, 4, 552, 548],⟨areaIndex (2,7,9),true,(87579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,5,9, false⟩,[528, 52, 51, 570, 526, 27],⟨areaIndex (5,7,9),false,(73291/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,5, true⟩,[529, 25, 27, 14, 529],⟨areaIndex (3,5,8),false,(50817/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[27, 539, 28, 569, 8, 554, 33],⟨areaIndex (2,7,8),true,(64111/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[37, 539, 53, 29, 31, 30, 542],⟨areaIndex (3,8,9),true,(3103/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,7,9, true⟩,[38, 540, 54, 30, 26, 3],⟨areaIndex (7,8,9),false,(39773/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,2, false⟩,[531, 45, 15, 31, 9, 10],⟨areaIndex (0,2,8),true,(2511/15625)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(2511/15625)⟩, ⟨areaIndex (7,8,9),false,(39773/200000)⟩, ⟨areaIndex (3,8,9),true,(3103/31250)⟩,
   ⟨areaIndex (2,7,8),true,(64111/500000)⟩, ⟨areaIndex (3,5,8),false,(50817/125000)⟩, ⟨areaIndex (5,7,9),false,(73291/200000)⟩,
   ⟨areaIndex (2,7,9),true,(87579/500000)⟩, ⟨areaIndex (2,5,7),false,(126607/250000)⟩, ⟨areaIndex (2,3,4),false,(656897/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(149799/250000)⟩, ⟨areaIndex (0,2,5),true,(158589/500000)⟩, ⟨areaIndex (0,2,9),true,(83779/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,5,9, false⟩,[532, 46, 16, 32, 532],⟨areaIndex (5,8,9),false,(371609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,2, true⟩,[52, 540, 29, 57, 54, 536],⟨areaIndex (0,2,7),false,(559819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[53, 541, 30, 58, 22, 50, 552],⟨areaIndex (3,4,7),true,(79833/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[54, 542, 31, 59, 47, 33, 36],⟨areaIndex (3,5,7),true,(27377/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[12, 1, 562, 31, 4, 23, 577],⟨areaIndex (0,7,8),true,(36141/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[497, 1, 42, 32, 497],⟨areaIndex (2,3,7),false,(93477/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[498, 36, 562, 20, 16, 50],⟨areaIndex (0,5,8),true,(32809/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[14, 549, 10, 563, 544, 5],⟨areaIndex (0,2,8),false,(146977/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[15, 550, 11, 564, 587, 542, 49],⟨areaIndex (0,3,8),false,(566543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[16, 551, 12, 565, 20, 541, 26],⟨areaIndex (0,8,9),false,(29471/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[17, 552, 13, 566, 502, 4],⟨areaIndex (2,3,8),false,(642543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,7, true⟩,[18, 553, 14, 567, 18],⟨areaIndex (2,7,8),false,(80107/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(80107/250000)⟩, ⟨areaIndex (2,3,8),false,(642543/1000000)⟩, ⟨areaIndex (0,8,9),false,(29471/50000)⟩,
   ⟨areaIndex (0,3,8),false,(566543/1000000)⟩, ⟨areaIndex (0,2,8),false,(146977/250000)⟩, ⟨areaIndex (0,5,8),true,(32809/250000)⟩,
   ⟨areaIndex (2,3,7),false,(93477/250000)⟩, ⟨areaIndex (0,7,8),true,(36141/250000)⟩, ⟨areaIndex (3,5,7),true,(27377/125000)⟩,
   ⟨areaIndex (3,4,7),true,(79833/500000)⟩, ⟨areaIndex (0,2,7),false,(559819/1000000)⟩, ⟨areaIndex (5,8,9),false,(371609/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[19, 554, 15, 568, 540, 57],⟨areaIndex (2,8,9),false,(131191/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[20, 555, 16, 569, 56, 9],⟨areaIndex (3,5,8),true,(84697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[21, 556, 17, 570, 41, 53],⟨areaIndex (3,7,8),false,(117373/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[22, 557, 18, 571, 570, 44],⟨areaIndex (5,8,9),true,(31271/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(31271/200000)⟩, ⟨areaIndex (3,7,8),false,(117373/500000)⟩, ⟨areaIndex (3,5,8),true,(84697/500000)⟩,
   ⟨areaIndex (2,8,9),false,(131191/200000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(57734733/250000000)⟩, ⟨areaIndex (0,2,3),false,(841719/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(58137/250000)⟩, ⟨areaIndex (0,2,4),false,(429153/500000)⟩, ⟨areaIndex (0,2,5),true,(158589/500000)⟩,
   ⟨areaIndex (0,2,8),true,(2511/15625)⟩, ⟨areaIndex (0,2,8),false,(146977/250000)⟩, ⟨areaIndex (0,3,4),true,(414129/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(87927/125000)⟩, ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),false,(144247/500000)⟩, ⟨areaIndex (0,3,8),true,(340987/1000000)⟩, ⟨areaIndex (0,3,8),false,(566543/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(50401/500000)⟩, ⟨areaIndex (0,4,5),true,(158589/500000)⟩, ⟨areaIndex (0,4,7),true,(80923/500000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),false,(567079/1000000)⟩, ⟨areaIndex (0,5,8),true,(32809/250000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,7,8),true,(36141/250000)⟩, ⟨areaIndex (0,7,9),true,(138559/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(349687/1000000)⟩, ⟨areaIndex (0,8,9),true,(187957/500000)⟩, ⟨areaIndex (0,8,9),false,(29471/50000)⟩,
   ⟨areaIndex (2,3,5),true,(87927/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(148521/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(93477/250000)⟩, ⟨areaIndex (2,3,8),true,(380229/1000000)⟩, ⟨areaIndex (2,3,8),false,(642543/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(149799/250000)⟩, ⟨areaIndex (2,5,7),true,(78519/250000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,9),false,(35729857/39250000)⟩,
   ⟨areaIndex (2,7,8),true,(64111/500000)⟩, ⟨areaIndex (2,7,8),false,(80107/250000)⟩, ⟨areaIndex (2,7,9),true,(87579/500000)⟩,
   ⟨areaIndex (2,8,9),true,(99007/250000)⟩, ⟨areaIndex (2,8,9),false,(131191/200000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(79833/500000)⟩, ⟨areaIndex (3,5,7),true,(27377/125000)⟩, ⟨areaIndex (3,5,8),true,(84697/500000)⟩,
   ⟨areaIndex (3,5,8),false,(50817/125000)⟩, ⟨areaIndex (3,7,8),true,(6477/62500)⟩, ⟨areaIndex (3,7,8),false,(117373/500000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(3103/31250)⟩, ⟨areaIndex (3,8,9),false,(442623/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(157429/1000000)⟩, ⟨areaIndex (5,7,9),false,(73291/200000)⟩,
   ⟨areaIndex (5,8,9),true,(31271/200000)⟩, ⟨areaIndex (5,8,9),false,(371609/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),false,(39773/200000)⟩]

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
  have hsub : exported.all (state45.contains) = true := by decide +kernel
  intro e he
  exact hb46 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RpmpmStage0
