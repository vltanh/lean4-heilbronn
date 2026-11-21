module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmpmppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmpppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121797/1000000),(327237/500000)), ((52949/500000),(589857/1000000)), ((93/250),(434697/500000)), ((416059/1000000),(907/1000)), ((52949/500000),(48563/62500)), ((77067/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((14287/40000),(434697/500000)), ((7613/62500),(70507/100000)), ((52949/500000),(652311/1000000)), ((49191/200000),(103829/125000)), ((395101/500000),(1)), ((97469/500000),(119149/157000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,5,9),false,(76495827401/78500000000)⟩,
   ⟨areaIndex (1,4,5),false,(48563/62500)⟩, ⟨areaIndex (1,3,5),false,(495075743/500000000)⟩, ⟨areaIndex (0,5,9),false,(878203/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(878203/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(381752209491/500000000000)⟩,
   ⟨areaIndex (0,1,9),false,(56212028334387/78500000000000)⟩, ⟨areaIndex (0,1,5),false,(518014186971/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(401714114391/500000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (76495827401/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (48563/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495075743/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (878203/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (878203/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 5]), ((-1),[0, 2])] (381752209491/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (56212028334387/78500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (518014186971/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (401714114391/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨7,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 1 2 5 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 7 2 3 5 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 9 2 3 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 0 5 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 9 0 2 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 5 1 3 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 9 1 3 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 4 0 2 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,1,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,5,9) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,3,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,5,7) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,5,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 0 8 1 2 3 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 0 8 2 3 5 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 7 0 1 5 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 3 7 1 2 5 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,5,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,3,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,5,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 5 0 3 8 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 4 8 1 2 3 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,4,5,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def terms49 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (2,3,4) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 20, 12],⟨areaIndex (2,5,7),false,(144863/200000)⟩⟩, .regular ⟨.polynomial 0,[1, 24, 21],⟨areaIndex (5,7,9),false,(107663/200000)⟩⟩,
   .regular ⟨.polynomial 1,[60, 23, 56, 41, 9],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 2,[32, 24, 30, 26, 4],⟨areaIndex (2,7,9),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[56, 41, 55, 42, 15],⟨areaIndex (3,5,7),true,(28157/250000)⟩⟩, .regular ⟨.polynomial 4,[61, 26, 50, 2, 7],⟨areaIndex (0,2,5),true,(96427/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[36, 19, 28, 1, 5],⟨areaIndex (3,5,8),true,(6473/62500)⟩⟩, .regular ⟨.polynomial 6,[54, 3, 50, 30, 5],⟨areaIndex (0,2,7),true,(96779/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[53, 4, 51, 29, 15],⟨areaIndex (5,7,9),true,(130681/1000000)⟩⟩, .regular ⟨.polynomial 8,[32, 64, 0, 67, 5, 65, 9],⟨areaIndex (0,1,7),true,(27109/250000)⟩⟩,
   .regular ⟨.polynomial 9,[40, 53, 27, 2, 37, 57, 10],⟨areaIndex (0,3,7),true,(109291/1000000)⟩⟩, .regular ⟨.polynomial 10,[41, 54, 34, 60, 40, 56, 18],⟨areaIndex (3,5,7),true,(6711/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(6711/40000)⟩, ⟨areaIndex (0,3,7),true,(109291/1000000)⟩, ⟨areaIndex (0,1,7),true,(27109/250000)⟩,
   ⟨areaIndex (5,7,9),true,(130681/1000000)⟩, ⟨areaIndex (0,2,7),true,(96779/1000000)⟩, ⟨areaIndex (3,5,8),true,(6473/62500)⟩,
   ⟨areaIndex (0,2,5),true,(96427/1000000)⟩, ⟨areaIndex (3,5,7),true,(28157/250000)⟩, ⟨areaIndex (2,7,9),true,(93731/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (5,7,9),false,(107663/200000)⟩, ⟨areaIndex (2,5,7),false,(144863/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[59, 47, 55, 50, 57, 49, 23],⟨areaIndex (5,7,9),true,(144923/1000000)⟩⟩, .regular ⟨.polynomial 12,[30, 53, 34, 50, 40, 46, 14],⟨areaIndex (1,7,9),true,(10269/100000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 0, 37, 69, 61, 53, 16],⟨areaIndex (0,2,7),true,(29167/250000)⟩⟩, .regular ⟨.polynomial 14,[52, 36, 31, 12, 50, 38, 16],⟨areaIndex (1,7,9),true,(103891/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 55, 49, 43, 53, 37, 20],⟨areaIndex (2,7,9),true,(107147/1000000)⟩⟩, .regular ⟨.polynomial 16,[2, 35, 0, 70, 60, 48, 24],⟨areaIndex (3,4,7),true,(3003/31250)⟩⟩,
   .regular ⟨.polynomial 17,[8, 7, 55],⟨areaIndex (0,1,3),true,(310727/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 62, 2],⟨areaIndex (0,2,9),true,(63363/200000)⟩⟩,
   .regular ⟨.polynomial 19,[70, 66, 13],⟨areaIndex (0,3,5),true,(9049/31250)⟩⟩, .regular ⟨.polynomial 20,[50, 46, 3],⟨areaIndex (2,3,4),true,(17631/62500)⟩⟩,
   .regular ⟨.polynomial 21,[22, 5, 9],⟨areaIndex (2,5,7),false,(131649/200000)⟩⟩, .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [70, 0] ⟨areaIndex (0,2,5),true,(49739/500000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(49739/500000)⟩, ⟨areaIndex (2,5,7),false,(131649/200000)⟩, ⟨areaIndex (2,3,4),true,(17631/62500)⟩,
   ⟨areaIndex (0,3,5),true,(9049/31250)⟩, ⟨areaIndex (0,2,9),true,(63363/200000)⟩, ⟨areaIndex (0,1,3),true,(310727/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(3003/31250)⟩, ⟨areaIndex (2,7,9),true,(107147/1000000)⟩, ⟨areaIndex (1,7,9),true,(103891/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(29167/250000)⟩, ⟨areaIndex (1,7,9),true,(10269/100000)⟩, ⟨areaIndex (5,7,9),true,(144923/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(44869/62500)⟩⟩,
   .regular ⟨.polynomial 24,[52],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[38, 64, 16, 17, 7, 66, 54],⟨areaIndex (2,7,9),true,(118907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[37, 12, 71, 18, 38, 33],⟨areaIndex (0,5,7),false,(704011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[36, 1, 72, 14, 82, 7, 47],⟨areaIndex (3,4,7),true,(2347/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[37, 2, 73, 15, 9, 60, 47],⟨areaIndex (3,5,7),true,(12951/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[38, 3, 74, 16, 81, 59, 46],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[38, 25, 78, 82, 75, 48, 19],⟨areaIndex (7,8,9),true,(49249/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[4, 46, 77, 79, 91, 30, 73],⟨areaIndex (1,2,8),true,(47323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[38, 3, 67, 71, 73, 61, 55],⟨areaIndex (2,7,9),true,(18681/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[38, 49, 67, 69, 75, 60, 58],⟨areaIndex (2,7,8),true,(57631/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(57631/500000)⟩, ⟨areaIndex (2,7,9),true,(18681/125000)⟩, ⟨areaIndex (1,2,8),true,(47323/500000)⟩,
   ⟨areaIndex (7,8,9),true,(49249/500000)⟩, ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (3,5,7),true,(12951/62500)⟩,
   ⟨areaIndex (3,4,7),true,(2347/15625)⟩, ⟨areaIndex (0,5,7),false,(704011/1000000)⟩, ⟨areaIndex (2,7,9),true,(118907/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(44869/62500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 6, 61, 65, 2, 72, 70],⟨areaIndex (1,7,8),true,(58667/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 6, 60, 66, 95, 18, 93],⟨areaIndex (0,1,7),true,(79987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[13, 7, 61, 67, 13],⟨areaIndex (2,5,7),false,(9481/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 53, 61, 63, 97, 96, 95],⟨areaIndex (0,1,8),true,(23419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 53, 4, 62, 18, 59, 10],⟨areaIndex (3,4,8),true,(523/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 54, 5, 63, 62, 28],⟨areaIndex (5,8,9),true,(128579/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 55],⟨areaIndex (2,3,5),true,(28711/40000)⟩⟩, .regular ⟨.polynomial 26,[56, 10],⟨areaIndex (2,5,9),true,(174587/250000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 92, 78],⟨areaIndex (0,1,4),true,(60619/200000)⟩⟩, .regular ⟨.polynomial 28,[7, 88, 29],⟨areaIndex (0,1,9),true,(71373/200000)⟩⟩,
   .regular ⟨.polynomial 29,[96, 94, 5],⟨areaIndex (0,3,4),true,(1267/4000)⟩⟩, .regular ⟨.polynomial 30,[93, 89, 5],⟨areaIndex (0,5,9),true,(314579/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(314579/1000000)⟩, ⟨areaIndex (0,3,4),true,(1267/4000)⟩, ⟨areaIndex (0,1,9),true,(71373/200000)⟩,
   ⟨areaIndex (0,1,4),true,(60619/200000)⟩, ⟨areaIndex (2,5,9),true,(174587/250000)⟩, ⟨areaIndex (2,3,5),true,(28711/40000)⟩,
   ⟨areaIndex (5,8,9),true,(128579/1000000)⟩, ⟨areaIndex (3,4,8),true,(523/4000)⟩, ⟨areaIndex (0,1,8),true,(23419/200000)⟩,
   ⟨areaIndex (2,5,7),false,(9481/15625)⟩, ⟨areaIndex (0,1,7),true,(79987/500000)⟩, ⟨areaIndex (1,7,8),true,(58667/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[85, 11, 16],⟨areaIndex (1,3,8),true,(328259/1000000)⟩⟩, .regular ⟨.polynomial 32,[81, 12, 62],⟨areaIndex (1,5,7),true,(151667/500000)⟩⟩,
   .regular ⟨.polynomial 33,[72, 14, 63],⟨areaIndex (2,5,7),true,(150631/500000)⟩⟩, .regular ⟨.polynomial 0,[51, 0, 16],⟨areaIndex (5,7,9),false,(91921/200000)⟩⟩,
   .regular ⟨.polynomial 1,[110, 8, 28, 91, 59],⟨areaIndex (1,2,5),true,(106913/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 71, 80, 72, 26],⟨areaIndex (3,5,9),true,(104579/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 67, 76, 23, 15],⟨areaIndex (3,5,8),true,(14177/100000)⟩⟩, .regular ⟨.polynomial 35,[77, 42, 11, 68, 16],⟨areaIndex (5,8,9),true,(25849/200000)⟩⟩,
   .regular ⟨.polynomial 6,[103, 21, 99, 5, 4],⟨areaIndex (0,2,7),true,(151681/1000000)⟩⟩, .regular ⟨.polynomial 7,[9, 22, 100, 13, 64],⟨areaIndex (5,7,9),true,(6453/40000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 101, 4, 1, 85, 105, 58],⟨areaIndex (0,3,7),true,(59629/500000)⟩⟩, .regular ⟨.polynomial 36,[100, 105, 16, 19, 6, 109, 63],⟨areaIndex (0,2,8),true,(5183/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(5183/50000)⟩, ⟨areaIndex (0,3,7),true,(59629/500000)⟩, ⟨areaIndex (5,7,9),true,(6453/40000)⟩,
   ⟨areaIndex (0,2,7),true,(151681/1000000)⟩, ⟨areaIndex (5,8,9),true,(25849/200000)⟩, ⟨areaIndex (3,5,8),true,(14177/100000)⟩,
   ⟨areaIndex (3,5,9),true,(104579/1000000)⟩, ⟨areaIndex (1,2,5),true,(106913/1000000)⟩, ⟨areaIndex (5,7,9),false,(91921/200000)⟩,
   ⟨areaIndex (2,5,7),true,(150631/500000)⟩, ⟨areaIndex (1,5,7),true,(151667/500000)⟩, ⟨areaIndex (1,3,8),true,(328259/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[6, 0, 16, 110, 87, 106, 35],⟨areaIndex (0,8,9),true,(93093/1000000)⟩⟩, .regular ⟨.polynomial 14,[98, 17, 77, 8, 96, 10, 36],⟨areaIndex (1,7,9),true,(56729/500000)⟩⟩,
   .regular ⟨.polynomial 38,[118, 27, 14, 102, 16, 11, 64],⟨areaIndex (0,2,7),true,(154611/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 79, 19, 100, 102, 32, 65],⟨areaIndex (2,3,7),true,(96627/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[26, 5, 101],⟨areaIndex (0,1,3),true,(46529/125000)⟩⟩, .regular ⟨.polynomial 19,[115, 111, 10],⟨areaIndex (0,3,5),true,(32777/100000)⟩⟩,
   .regular ⟨.polynomial 40,[112, 5, 10],⟨areaIndex (0,5,9),true,(157669/500000)⟩⟩, .regular ⟨.polynomial 20,[3, 92, 37],⟨areaIndex (2,3,4),true,(67967/200000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 32, 36],⟨areaIndex (2,3,8),true,(164907/500000)⟩⟩, .regular ⟨.polynomial 21,[69, 34, 11],⟨areaIndex (2,5,7),false,(299771/500000)⟩⟩,
   .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [117, 0] ⟨areaIndex (0,2,5),true,(3609/31250)⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(132033/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(132033/200000)⟩, ⟨areaIndex (0,2,5),true,(3609/31250)⟩, ⟨areaIndex (2,5,7),false,(299771/500000)⟩,
   ⟨areaIndex (2,3,8),true,(164907/500000)⟩, ⟨areaIndex (2,3,4),true,(67967/200000)⟩, ⟨areaIndex (0,5,9),true,(157669/500000)⟩,
   ⟨areaIndex (0,3,5),true,(32777/100000)⟩, ⟨areaIndex (0,1,3),true,(46529/125000)⟩, ⟨areaIndex (2,3,7),true,(96627/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(154611/1000000)⟩, ⟨areaIndex (1,7,9),true,(56729/500000)⟩, ⟨areaIndex (0,8,9),true,(93093/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[79, 37, 115, 9, 80, 77],⟨areaIndex (0,5,7),false,(336859/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[80, 38, 116, 10, 2, 73],⟨areaIndex (2,5,7),false,(141857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[81, 39, 117, 11, 27, 6, 92],⟨areaIndex (3,4,7),true,(8713/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[82, 40, 118, 12, 9, 32, 21],⟨areaIndex (3,5,7),true,(234813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[83, 41, 119, 13, 126, 7, 91],⟨areaIndex (3,7,8),true,(62367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[84, 42, 120, 14, 10, 33],⟨areaIndex (5,7,9),true,(10093/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[84, 23, 124, 128, 121, 94, 0],⟨areaIndex (7,8,9),true,(25063/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[6, 92, 123, 125, 137, 26, 119],⟨areaIndex (1,2,8),true,(2373/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[84, 4, 30, 117, 119, 107, 36],⟨areaIndex (2,7,9),true,(149857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[84, 95, 113, 115, 121, 106, 30],⟨areaIndex (2,7,8),true,(58963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[55, 7, 107, 18, 2, 33, 116],⟨areaIndex (1,7,8),true,(123809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[58, 7, 32, 19, 141, 18, 139],⟨areaIndex (0,1,7),true,(185747/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(185747/1000000)⟩, ⟨areaIndex (1,7,8),true,(123809/1000000)⟩, ⟨areaIndex (2,7,8),true,(58963/500000)⟩,
   ⟨areaIndex (2,7,9),true,(149857/1000000)⟩, ⟨areaIndex (1,2,8),true,(2373/25000)⟩, ⟨areaIndex (7,8,9),true,(25063/250000)⟩,
   ⟨areaIndex (5,7,9),true,(10093/62500)⟩, ⟨areaIndex (3,7,8),true,(62367/500000)⟩, ⟨areaIndex (3,5,7),true,(234813/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(8713/50000)⟩, ⟨areaIndex (2,5,7),false,(141857/250000)⟩, ⟨areaIndex (0,5,7),false,(336859/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 98, 106, 108, 142, 39, 140],⟨areaIndex (0,1,8),true,(30649/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 98, 3, 107, 17, 104, 10],⟨areaIndex (3,4,8),true,(146773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 99, 4, 108, 43, 10],⟨areaIndex (3,5,8),true,(78063/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[13, 100, 5, 109, 114, 33, 103],⟨areaIndex (3,8,9),true,(47703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 101, 6, 110, 44, 10],⟨areaIndex (5,8,9),true,(35231/250000)⟩⟩, .regular ⟨.polynomial 42,[12, 102],⟨areaIndex (1,3,5),true,(90573/125000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 103],⟨areaIndex (2,3,5),true,(90573/125000)⟩⟩, .regular ⟨.polynomial 26,[104, 12],⟨areaIndex (2,5,9),true,(350051/500000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 135, 30],⟨areaIndex (0,1,9),true,(78441/200000)⟩⟩, .regular ⟨.polynomial 29,[143, 141, 7],⟨areaIndex (0,3,4),true,(332773/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[140, 33, 5],⟨areaIndex (0,5,9),true,(327017/1000000)⟩⟩, .regular ⟨.polynomial 31,[132, 12, 18],⟨areaIndex (1,3,8),true,(341543/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(341543/1000000)⟩, ⟨areaIndex (0,5,9),true,(327017/1000000)⟩, ⟨areaIndex (0,3,4),true,(332773/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(78441/200000)⟩, ⟨areaIndex (2,5,9),true,(350051/500000)⟩, ⟨areaIndex (2,3,5),true,(90573/125000)⟩,
   ⟨areaIndex (1,3,5),true,(90573/125000)⟩, ⟨areaIndex (5,8,9),true,(35231/250000)⟩, ⟨areaIndex (3,8,9),true,(47703/500000)⟩,
   ⟨areaIndex (3,5,8),true,(78063/500000)⟩, ⟨areaIndex (3,4,8),true,(146773/1000000)⟩, ⟨areaIndex (0,1,8),true,(30649/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[128, 13, 109],⟨areaIndex (1,5,7),true,(309809/1000000)⟩⟩, .regular ⟨.polynomial 33,[119, 15, 110],⟨areaIndex (2,5,7),true,(151963/500000)⟩⟩,
   .regular ⟨.polynomial 1,[156, 6, 27, 137, 105],⟨areaIndex (1,2,5),true,(109293/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 117, 126, 118, 72],⟨areaIndex (3,5,9),true,(52729/500000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 13, 10, 122, 75],⟨areaIndex (1,5,8),true,(23277/250000)⟩⟩, .regular ⟨.polynomial 5,[10, 114, 123, 25, 27],⟨areaIndex (3,5,8),true,(78621/500000)⟩⟩,
   .regular ⟨.polynomial 35,[124, 24, 10, 115, 28],⟨areaIndex (5,8,9),true,(35303/250000)⟩⟩, .regular ⟨.polynomial 9,[12, 146, 3, 40, 130, 150, 103],⟨areaIndex (0,3,7),true,(120439/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[145, 150, 13, 19, 5, 154, 108],⟨areaIndex (0,2,8),true,(21743/200000)⟩⟩, .regular ⟨.polynomial 37,[5, 0, 13, 155, 132, 151, 80],⟨areaIndex (0,8,9),true,(93961/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 146, 14, 143, 133, 9, 81],⟨areaIndex (1,7,9),true,(22873/200000)⟩⟩, .regular ⟨.polynomial 38,[163, 26, 12, 147, 14, 9, 109],⟨areaIndex (0,2,7),true,(33567/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(33567/200000)⟩, ⟨areaIndex (1,7,9),true,(22873/200000)⟩, ⟨areaIndex (0,8,9),true,(93961/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(21743/200000)⟩, ⟨areaIndex (0,3,7),true,(120439/1000000)⟩, ⟨areaIndex (5,8,9),true,(35303/250000)⟩,
   ⟨areaIndex (3,5,8),true,(78621/500000)⟩, ⟨areaIndex (1,5,8),true,(23277/250000)⟩, ⟨areaIndex (3,5,9),true,(52729/500000)⟩,
   ⟨areaIndex (1,2,5),true,(109293/1000000)⟩, ⟨areaIndex (2,5,7),true,(151963/500000)⟩, ⟨areaIndex (1,5,7),true,(309809/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[9, 124, 16, 145, 147, 32, 110],⟨areaIndex (2,3,7),true,(19931/200000)⟩⟩, .regular ⟨.polynomial 17,[25, 5, 146],⟨areaIndex (0,1,3),true,(199593/500000)⟩⟩,
   .regular ⟨.polynomial 19,[160, 156, 8],⟨areaIndex (0,3,5),true,(171621/500000)⟩⟩, .regular ⟨.polynomial 40,[157, 5, 8],⟨areaIndex (0,5,9),true,(328173/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 29, 125],⟨areaIndex (1,5,7),true,(309917/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 138, 38],⟨areaIndex (2,3,4),true,(73383/200000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 32, 37],⟨areaIndex (2,3,8),true,(68463/200000)⟩⟩, .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [162, 41] ⟨areaIndex (0,2,5),true,(62123/500000)⟩,
   .regular ⟨.polynomial 23,[25],⟨areaIndex (3,4,5),false,(34427/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[124, 36, 160, 9, 125, 122],⟨areaIndex (0,5,7),false,(673201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[125, 37, 161, 10, 2, 118],⟨areaIndex (2,5,7),false,(564933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[126, 38, 162, 11, 25, 5, 137],⟨areaIndex (3,4,7),true,(4537/25000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(4537/25000)⟩, ⟨areaIndex (2,5,7),false,(564933/1000000)⟩, ⟨areaIndex (0,5,7),false,(673201/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(34427/125000)⟩, ⟨areaIndex (0,2,5),true,(62123/500000)⟩, ⟨areaIndex (2,3,8),true,(68463/200000)⟩,
   ⟨areaIndex (2,3,4),true,(73383/200000)⟩, ⟨areaIndex (1,5,7),true,(309917/1000000)⟩, ⟨areaIndex (0,5,9),true,(328173/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(171621/500000)⟩, ⟨areaIndex (0,1,3),true,(199593/500000)⟩, ⟨areaIndex (2,3,7),true,(19931/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[127, 39, 163, 12, 9, 29, 20],⟨areaIndex (3,5,7),true,(239769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[128, 40, 164, 13, 171, 6, 33],⟨areaIndex (3,7,8),true,(126991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[129, 41, 165, 14, 10, 30],⟨areaIndex (5,7,9),true,(4117/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[129, 21, 169, 173, 166, 139, 0],⟨areaIndex (7,8,9),true,(10059/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[6, 137, 168, 170, 182, 25, 164],⟨areaIndex (1,2,8),true,(381/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[129, 4, 12, 162, 164, 152, 33],⟨areaIndex (2,7,9),true,(75011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[129, 140, 25, 160, 166, 151, 28],⟨areaIndex (2,7,8),true,(23649/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[100, 7, 152, 18, 2, 31, 161],⟨areaIndex (1,7,8),true,(201/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[103, 7, 30, 19, 186, 18, 184],⟨areaIndex (0,1,7),true,(195599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[104, 8, 31, 20, 102, 12],⟨areaIndex (3,4,7),false,(430443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[105, 28, 152, 15, 31, 40],⟨areaIndex (1,5,8),true,(93243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 144, 4, 153, 17, 150, 11],⟨areaIndex (3,4,8),true,(152657/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(152657/1000000)⟩, ⟨areaIndex (1,5,8),true,(93243/1000000)⟩, ⟨areaIndex (3,4,7),false,(430443/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(195599/1000000)⟩, ⟨areaIndex (1,7,8),true,(201/1600)⟩, ⟨areaIndex (2,7,8),true,(23649/200000)⟩,
   ⟨areaIndex (2,7,9),true,(75011/500000)⟩, ⟨areaIndex (1,2,8),true,(381/4000)⟩, ⟨areaIndex (7,8,9),true,(10059/100000)⟩,
   ⟨areaIndex (5,7,9),true,(4117/25000)⟩, ⟨areaIndex (3,7,8),true,(126991/1000000)⟩, ⟨areaIndex (3,5,7),true,(239769/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 145, 5, 154, 41, 11],⟨areaIndex (3,5,8),true,(158753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[14, 146, 6, 155, 160, 33, 149],⟨areaIndex (3,8,9),true,(95607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 147, 7, 156, 42, 11],⟨areaIndex (5,8,9),true,(142361/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 148],⟨areaIndex (1,3,5),true,(726841/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 149],⟨areaIndex (2,3,5),true,(726841/1000000)⟩⟩, .regular ⟨.polynomial 26,[150, 13],⟨areaIndex (2,5,9),true,(17511/25000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 181, 31],⟨areaIndex (0,1,9),true,(100741/250000)⟩⟩, .regular ⟨.polynomial 29,[189, 187, 7],⟨areaIndex (0,3,4),true,(338657/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[186, 34, 5],⟨areaIndex (0,5,9),true,(164661/500000)⟩⟩, .regular ⟨.polynomial 31,[178, 13, 19],⟨areaIndex (1,3,8),true,(21601/62500)⟩⟩,
   .regular ⟨.polynomial 32,[11, 14, 155],⟨areaIndex (1,5,7),true,(77967/250000)⟩⟩, .regular ⟨.polynomial 33,[165, 16, 156],⟨areaIndex (2,5,7),true,(60849/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(60849/200000)⟩, ⟨areaIndex (1,5,7),true,(77967/250000)⟩, ⟨areaIndex (1,3,8),true,(21601/62500)⟩,
   ⟨areaIndex (0,5,9),true,(164661/500000)⟩, ⟨areaIndex (0,3,4),true,(338657/1000000)⟩, ⟨areaIndex (0,1,9),true,(100741/250000)⟩,
   ⟨areaIndex (2,5,9),true,(17511/25000)⟩, ⟨areaIndex (2,3,5),true,(726841/1000000)⟩, ⟨areaIndex (1,3,5),true,(726841/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(142361/1000000)⟩, ⟨areaIndex (3,8,9),true,(95607/1000000)⟩, ⟨areaIndex (3,5,8),true,(158753/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 1,[202, 6, 28, 183, 151],⟨areaIndex (1,2,5),true,(6907/62500)⟩⟩, .regular ⟨.polynomial 45,[5, 161, 41, 163, 15],⟨areaIndex (0,3,9),true,(9919/100000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 164, 173, 165, 119],⟨areaIndex (3,5,9),true,(105749/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 14, 11, 169, 122],⟨areaIndex (1,5,8),true,(9387/100000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 161, 170, 27, 29],⟨areaIndex (3,5,8),true,(39781/250000)⟩⟩, .regular ⟨.polynomial 35,[171, 26, 11, 162, 30],⟨areaIndex (5,8,9),true,(142417/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 193, 3, 42, 177, 197, 150],⟨areaIndex (0,3,7),true,(7641/62500)⟩⟩, .regular ⟨.polynomial 12,[4, 191, 13, 188, 178, 8, 126],⟨areaIndex (1,7,9),true,(1433/12500)⟩⟩,
   .regular ⟨.polynomial 46,[202, 14, 18, 36, 6, 174, 127],⟨areaIndex (0,8,9),true,(95087/1000000)⟩⟩, .regular ⟨.polynomial 38,[209, 27, 12, 193, 14, 9, 155],⟨areaIndex (0,2,7),true,(85779/500000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 170, 16, 191, 193, 33, 156],⟨areaIndex (2,3,7),true,(100277/1000000)⟩⟩, .regular ⟨.polynomial 47,[196, 169, 18, 189, 10, 23, 159],⟨areaIndex (2,4,8),true,(94041/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(94041/1000000)⟩, ⟨areaIndex (2,3,7),true,(100277/1000000)⟩, ⟨areaIndex (0,2,7),true,(85779/500000)⟩,
   ⟨areaIndex (0,8,9),true,(95087/1000000)⟩, ⟨areaIndex (1,7,9),true,(1433/12500)⟩, ⟨areaIndex (0,3,7),true,(7641/62500)⟩,
   ⟨areaIndex (5,8,9),true,(142417/1000000)⟩, ⟨areaIndex (3,5,8),true,(39781/250000)⟩, ⟨areaIndex (1,5,8),true,(9387/100000)⟩,
   ⟨areaIndex (3,5,9),true,(105749/1000000)⟩, ⟨areaIndex (0,3,9),true,(9919/100000)⟩, ⟨areaIndex (1,2,5),true,(6907/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 17,[27, 5, 193],⟨areaIndex (0,1,3),true,(82171/200000)⟩⟩, .regular ⟨.polynomial 19,[207, 203, 8],⟨areaIndex (0,3,5),true,(86281/250000)⟩⟩,
   .regular ⟨.polynomial 40,[204, 5, 8],⟨areaIndex (0,5,9),true,(41313/125000)⟩⟩, .regular ⟨.polynomial 44,[11, 31, 172],⟨areaIndex (1,5,7),true,(62499/200000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 185, 40],⟨areaIndex (2,3,4),true,(374757/1000000)⟩⟩, .regular ⟨.polynomial 41,[6, 34, 39],⟨areaIndex (2,3,8),true,(345513/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 184, 176],⟨areaIndex (2,4,5),true,(280041/1000000)⟩⟩, .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [210, 44] ⟨areaIndex (0,2,5),true,(124927/1000000)⟩,
   .regular ⟨.polynomial 23,[27],⟨areaIndex (3,4,5),false,(273159/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(719959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[173, 40, 209, 12, 174, 171],⟨areaIndex (0,5,7),false,(21031/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[174, 41, 210, 13, 3, 167],⟨areaIndex (2,5,7),false,(28227/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(28227/50000)⟩, ⟨areaIndex (0,5,7),false,(21031/31250)⟩, ⟨areaIndex (2,3,4),false,(719959/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(273159/1000000)⟩, ⟨areaIndex (0,2,5),true,(124927/1000000)⟩, ⟨areaIndex (2,4,5),true,(280041/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(345513/1000000)⟩, ⟨areaIndex (2,3,4),true,(374757/1000000)⟩, ⟨areaIndex (1,5,7),true,(62499/200000)⟩,
   ⟨areaIndex (0,5,9),true,(41313/125000)⟩, ⟨areaIndex (0,3,5),true,(86281/250000)⟩, ⟨areaIndex (0,1,3),true,(82171/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[175, 42, 211, 14, 28, 7, 186],⟨areaIndex (3,4,7),true,(9193/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[176, 43, 212, 15, 11, 32, 22],⟨areaIndex (3,5,7),true,(60181/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[177, 44, 213, 16, 220, 8, 36],⟨areaIndex (3,7,8),true,(63741/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[178, 45, 214, 17, 12, 33],⟨areaIndex (5,7,9),true,(41327/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[178, 23, 218, 222, 215, 188, 0],⟨areaIndex (7,8,9),true,(100657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[6, 186, 217, 219, 231, 28, 213],⟨areaIndex (1,2,8),true,(95419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[178, 4, 14, 211, 213, 201, 36],⟨areaIndex (2,7,9),true,(150053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[178, 189, 27, 209, 215, 200, 31],⟨areaIndex (2,7,8),true,(118283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 7, 201, 21, 2, 34, 210],⟨areaIndex (1,7,8),true,(126249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[152, 7, 33, 22, 235, 20, 233],⟨areaIndex (0,1,7),true,(199621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[153, 8, 34, 23, 12, 13],⟨areaIndex (3,4,7),false,(214529/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[154, 30, 201, 17, 34, 43],⟨areaIndex (1,5,8),true,(18783/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(18783/200000)⟩, ⟨areaIndex (3,4,7),false,(214529/500000)⟩, ⟨areaIndex (0,1,7),true,(199621/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(126249/1000000)⟩, ⟨areaIndex (2,7,8),true,(118283/1000000)⟩, ⟨areaIndex (2,7,9),true,(150053/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(95419/1000000)⟩, ⟨areaIndex (7,8,9),true,(100657/1000000)⟩, ⟨areaIndex (5,7,9),true,(41327/250000)⟩,
   ⟨areaIndex (3,7,8),true,(63741/500000)⟩, ⟨areaIndex (3,5,7),true,(60181/250000)⟩, ⟨areaIndex (3,4,7),true,(9193/50000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 193, 4, 202, 19, 199, 11],⟨areaIndex (3,4,8),true,(154383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 194, 5, 203, 44, 11],⟨areaIndex (3,5,8),true,(4981/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[14, 195, 6, 204, 209, 35, 198],⟨areaIndex (3,8,9),true,(95671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 196, 7, 205, 45, 11],⟨areaIndex (5,8,9),true,(142619/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 197],⟨areaIndex (1,3,5),true,(181833/250000)⟩⟩, .regular ⟨.polynomial 25,[14, 198],⟨areaIndex (2,3,5),true,(181833/250000)⟩⟩,
   .regular ⟨.polynomial 26,[199, 13],⟨areaIndex (2,5,9),true,(700507/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 230, 35],⟨areaIndex (0,1,9),true,(407261/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[238, 236, 7],⟨areaIndex (0,3,4),true,(340383/1000000)⟩⟩, .regular ⟨.polynomial 30,[235, 36, 5],⟨areaIndex (0,5,9),true,(165353/500000)⟩⟩,
   .regular ⟨.polynomial 31,[227, 13, 19],⟨areaIndex (1,3,8),true,(346731/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 14, 204],⟨areaIndex (1,5,7),true,(78291/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(78291/250000)⟩, ⟨areaIndex (1,3,8),true,(346731/1000000)⟩, ⟨areaIndex (0,5,9),true,(165353/500000)⟩,
   ⟨areaIndex (0,3,4),true,(340383/1000000)⟩, ⟨areaIndex (0,1,9),true,(407261/1000000)⟩, ⟨areaIndex (2,5,9),true,(700507/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(181833/250000)⟩, ⟨areaIndex (1,3,5),true,(181833/250000)⟩, ⟨areaIndex (5,8,9),true,(142619/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(95671/1000000)⟩, ⟨areaIndex (3,5,8),true,(4981/31250)⟩, ⟨areaIndex (3,4,8),true,(154383/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[214, 16, 205],⟨areaIndex (2,5,7),true,(304283/1000000)⟩⟩, .regular ⟨.polynomial 1,[251, 6, 29, 232, 200],⟨areaIndex (1,2,5),true,(27653/250000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 210, 43, 212, 15],⟨areaIndex (0,3,9),true,(50139/500000)⟩⟩, .regular ⟨.polynomial 34,[9, 213, 222, 214, 29],⟨areaIndex (3,5,9),true,(21193/200000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 14, 11, 218, 171],⟨areaIndex (1,5,8),true,(1469/15625)⟩⟩, .regular ⟨.polynomial 5,[11, 210, 219, 27, 29],⟨areaIndex (3,5,8),true,(159473/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[220, 26, 11, 211, 30],⟨areaIndex (5,8,9),true,(14263/100000)⟩⟩, .regular ⟨.polynomial 9,[13, 242, 3, 45, 226, 246, 199],⟨areaIndex (0,3,7),true,(122779/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 240, 13, 237, 227, 8, 175],⟨areaIndex (1,7,9),true,(57401/500000)⟩⟩, .regular ⟨.polynomial 46,[251, 14, 18, 37, 6, 223, 176],⟨areaIndex (0,8,9),true,(47643/500000)⟩⟩,
   .regular ⟨.polynomial 38,[258, 27, 12, 242, 14, 9, 204],⟨areaIndex (0,2,7),true,(173051/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 219, 16, 240, 242, 33, 205],⟨areaIndex (2,3,7),true,(3137/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(3137/31250)⟩, ⟨areaIndex (0,2,7),true,(173051/1000000)⟩, ⟨areaIndex (0,8,9),true,(47643/500000)⟩,
   ⟨areaIndex (1,7,9),true,(57401/500000)⟩, ⟨areaIndex (0,3,7),true,(122779/1000000)⟩, ⟨areaIndex (5,8,9),true,(14263/100000)⟩,
   ⟨areaIndex (3,5,8),true,(159473/1000000)⟩, ⟨areaIndex (1,5,8),true,(1469/15625)⟩, ⟨areaIndex (3,5,9),true,(21193/200000)⟩,
   ⟨areaIndex (0,3,9),true,(50139/500000)⟩, ⟨areaIndex (1,2,5),true,(27653/250000)⟩, ⟨areaIndex (2,5,7),true,(304283/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 47,[245, 218, 18, 238, 10, 23, 208],⟨areaIndex (2,4,8),true,(11787/125000)⟩⟩, .regular ⟨.polynomial 17,[27, 5, 242],⟨areaIndex (0,1,3),true,(2077/5000)⟩⟩,
   .regular ⟨.polynomial 19,[256, 252, 8],⟨areaIndex (0,3,5),true,(345473/1000000)⟩⟩, .regular ⟨.polynomial 40,[253, 5, 8],⟨areaIndex (0,5,9),true,(82729/250000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 31, 221],⟨areaIndex (1,5,7),true,(62653/200000)⟩⟩, .regular ⟨.polynomial 20,[5, 234, 40],⟨areaIndex (2,3,4),true,(94311/250000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 34, 39],⟨areaIndex (2,3,8),true,(346149/1000000)⟩⟩, .regular ⟨.polynomial 48,[6, 233, 225],⟨areaIndex (2,4,5),true,(35037/125000)⟩⟩,
   .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [259, 44] ⟨areaIndex (0,2,5),true,(62517/500000)⟩, .regular ⟨.polynomial 23,[27],⟨areaIndex (3,4,5),false,(68167/250000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(89963/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[222, 40, 258, 12, 223, 220],⟨areaIndex (0,5,7),false,(672953/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(672953/1000000)⟩, ⟨areaIndex (2,3,4),false,(89963/125000)⟩, ⟨areaIndex (3,4,5),false,(68167/250000)⟩,
   ⟨areaIndex (0,2,5),true,(62517/500000)⟩, ⟨areaIndex (2,4,5),true,(35037/125000)⟩, ⟨areaIndex (2,3,8),true,(346149/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(94311/250000)⟩, ⟨areaIndex (1,5,7),true,(62653/200000)⟩, ⟨areaIndex (0,5,9),true,(82729/250000)⟩,
   ⟨areaIndex (0,3,5),true,(345473/1000000)⟩, ⟨areaIndex (0,1,3),true,(2077/5000)⟩, ⟨areaIndex (2,4,8),true,(11787/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[223, 41, 259, 13, 3, 216],⟨areaIndex (2,5,7),false,(56447/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[224, 42, 260, 14, 28, 7, 235],⟨areaIndex (3,4,7),true,(92289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[225, 43, 261, 15, 11, 32, 22],⟨areaIndex (3,5,7),true,(30127/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[226, 44, 262, 16, 269, 8, 36],⟨areaIndex (3,7,8),true,(127589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[227, 45, 263, 17, 12, 33],⟨areaIndex (5,7,9),true,(8271/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[227, 23, 267, 271, 264, 237, 0],⟨areaIndex (7,8,9),true,(100669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[6, 235, 266, 268, 280, 28, 262],⟨areaIndex (1,2,8),true,(95433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[7, 236, 267, 269, 28, 27, 239],⟨areaIndex (3,8,9),true,(95797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[228, 5, 15, 261, 263, 251, 37],⟨areaIndex (2,7,9),true,(7503/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[228, 239, 28, 259, 265, 250, 32],⟨areaIndex (2,7,8),true,(7393/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 8, 251, 22, 3, 35, 260],⟨areaIndex (1,7,8),true,(126411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[202, 8, 34, 23, 285, 21, 283],⟨areaIndex (0,1,7),true,(201159/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(201159/1000000)⟩, ⟨areaIndex (1,7,8),true,(126411/1000000)⟩, ⟨areaIndex (2,7,8),true,(7393/62500)⟩,
   ⟨areaIndex (2,7,9),true,(7503/50000)⟩, ⟨areaIndex (3,8,9),true,(95797/1000000)⟩, ⟨areaIndex (1,2,8),true,(95433/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(100669/1000000)⟩, ⟨areaIndex (5,7,9),true,(8271/50000)⟩, ⟨areaIndex (3,7,8),true,(127589/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(30127/125000)⟩, ⟨areaIndex (3,4,7),true,(92289/500000)⟩, ⟨areaIndex (2,5,7),false,(56447/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[203, 9, 35, 24, 13, 14],⟨areaIndex (3,4,7),false,(21439/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[204, 31, 251, 18, 35, 44],⟨areaIndex (1,5,8),true,(3761/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 243, 4, 252, 20, 249, 12],⟨areaIndex (3,4,8),true,(154919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[14, 244, 5, 253, 45, 12],⟨areaIndex (3,5,8),true,(159541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 245, 6, 254, 45, 11],⟨areaIndex (5,8,9),true,(71333/500000)⟩⟩, .regular ⟨.polynomial 42,[13, 246],⟨areaIndex (1,3,5),true,(727439/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 247],⟨areaIndex (2,3,5),true,(727439/1000000)⟩⟩, .regular ⟨.polynomial 26,[248, 13],⟨areaIndex (2,5,9),true,(700519/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 279, 35],⟨areaIndex (0,1,9),true,(408961/1000000)⟩⟩, .regular ⟨.polynomial 29,[287, 285, 6],⟨areaIndex (0,3,4),true,(340919/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[284, 36, 5],⟨areaIndex (0,5,9),true,(41369/125000)⟩⟩, .regular ⟨.polynomial 31,[276, 12, 19],⟨areaIndex (1,3,8),true,(347/1000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(347/1000)⟩, ⟨areaIndex (0,5,9),true,(41369/125000)⟩, ⟨areaIndex (0,3,4),true,(340919/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(408961/1000000)⟩, ⟨areaIndex (2,5,9),true,(700519/1000000)⟩, ⟨areaIndex (2,3,5),true,(727439/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(727439/1000000)⟩, ⟨areaIndex (5,8,9),true,(71333/500000)⟩, ⟨areaIndex (3,5,8),true,(159541/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(154919/1000000)⟩, ⟨areaIndex (1,5,8),true,(3761/40000)⟩, ⟨areaIndex (3,4,7),false,(21439/50000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 32,[10, 13, 253],⟨areaIndex (1,5,7),true,(78359/250000)⟩⟩, .regular ⟨.polynomial 33,[263, 15, 254],⟨areaIndex (2,5,7),true,(9509/31250)⟩⟩,
   .regular ⟨.polynomial 1,[300, 6, 29, 281, 249],⟨areaIndex (1,2,5),true,(27657/250000)⟩⟩, .regular ⟨.polynomial 45,[5, 259, 43, 261, 14],⟨areaIndex (0,3,9),true,(100573/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 262, 271, 263, 29],⟨areaIndex (3,5,9),true,(3313/31250)⟩⟩, .regular ⟨.polynomial 43,[2, 13, 11, 267, 220],⟨areaIndex (1,5,8),true,(94047/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 259, 268, 27, 29],⟨areaIndex (3,5,8),true,(159559/1000000)⟩⟩, .regular ⟨.polynomial 35,[269, 26, 11, 260, 30],⟨areaIndex (5,8,9),true,(35667/250000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 291, 3, 45, 275, 295, 248],⟨areaIndex (0,3,7),true,(122973/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 289, 13, 286, 276, 8, 224],⟨areaIndex (1,7,9),true,(114837/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[300, 14, 26, 37, 6, 272, 225],⟨areaIndex (0,8,9),true,(47673/500000)⟩⟩, .regular ⟨.polynomial 38,[307, 26, 12, 291, 14, 9, 253],⟨areaIndex (0,2,7),true,(21701/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(21701/125000)⟩, ⟨areaIndex (0,8,9),true,(47673/500000)⟩, ⟨areaIndex (1,7,9),true,(114837/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(122973/1000000)⟩, ⟨areaIndex (5,8,9),true,(35667/250000)⟩, ⟨areaIndex (3,5,8),true,(159559/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(94047/1000000)⟩, ⟨areaIndex (3,5,9),true,(3313/31250)⟩, ⟨areaIndex (0,3,9),true,(100573/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(27657/250000)⟩, ⟨areaIndex (2,5,7),true,(9509/31250)⟩, ⟨areaIndex (1,5,7),true,(78359/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[9, 268, 16, 289, 291, 33, 254],⟨areaIndex (2,3,7),true,(50207/500000)⟩⟩, .regular ⟨.polynomial 47,[294, 267, 18, 287, 10, 22, 257],⟨areaIndex (2,4,8),true,(2949/31250)⟩⟩,
   .regular ⟨.polynomial 17,[26, 5, 291],⟨areaIndex (0,1,3),true,(104283/250000)⟩⟩, .regular ⟨.polynomial 19,[305, 301, 8],⟨areaIndex (0,3,5),true,(345559/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[302, 5, 8],⟨areaIndex (0,5,9),true,(165507/500000)⟩⟩, .regular ⟨.polynomial 44,[11, 30, 270],⟨areaIndex (1,5,7),true,(156729/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 283, 40],⟨areaIndex (2,3,4),true,(47249/125000)⟩⟩, .regular ⟨.polynomial 41,[6, 33, 39],⟨areaIndex (2,3,8),true,(346291/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 282, 274],⟨areaIndex (2,4,5),true,(17523/62500)⟩⟩, .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [308, 44] ⟨areaIndex (0,2,5),true,(125053/1000000)⟩,
   .regular ⟨.polynomial 23,[27],⟨areaIndex (3,4,5),false,(272561/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(44977/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(44977/62500)⟩, ⟨areaIndex (3,4,5),false,(272561/1000000)⟩, ⟨areaIndex (0,2,5),true,(125053/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(17523/62500)⟩, ⟨areaIndex (2,3,8),true,(346291/1000000)⟩, ⟨areaIndex (2,3,4),true,(47249/125000)⟩,
   ⟨areaIndex (1,5,7),true,(156729/500000)⟩, ⟨areaIndex (0,5,9),true,(165507/500000)⟩, ⟨areaIndex (0,3,5),true,(345559/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(104283/250000)⟩, ⟨areaIndex (2,4,8),true,(2949/31250)⟩, ⟨areaIndex (2,3,7),true,(50207/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[271, 39, 307, 12, 272, 269],⟨areaIndex (0,5,7),false,(42059/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[272, 40, 308, 13, 3, 265],⟨areaIndex (2,5,7),false,(70557/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[273, 41, 309, 14, 28, 7, 284],⟨areaIndex (3,4,7),true,(46199/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[274, 42, 310, 15, 11, 32, 22],⟨areaIndex (3,5,7),true,(48217/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[275, 43, 311, 16, 318, 8, 44],⟨areaIndex (3,7,8),true,(63821/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[276, 44, 312, 17, 12, 33],⟨areaIndex (5,7,9),true,(165447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[276, 23, 316, 320, 313, 286, 0],⟨areaIndex (7,8,9),true,(100671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[6, 284, 315, 317, 329, 28, 311],⟨areaIndex (1,2,8),true,(23859/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[7, 285, 316, 318, 28, 27, 288],⟨areaIndex (3,8,9),true,(19169/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[277, 5, 15, 310, 312, 300, 37],⟨areaIndex (2,7,9),true,(150061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[277, 288, 28, 308, 314, 299, 32],⟨areaIndex (2,7,8),true,(118289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 8, 300, 22, 3, 35, 309],⟨areaIndex (1,7,8),true,(2529/20000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(2529/20000)⟩, ⟨areaIndex (2,7,8),true,(118289/1000000)⟩, ⟨areaIndex (2,7,9),true,(150061/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(19169/200000)⟩, ⟨areaIndex (1,2,8),true,(23859/250000)⟩, ⟨areaIndex (7,8,9),true,(100671/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(165447/1000000)⟩, ⟨areaIndex (3,7,8),true,(63821/500000)⟩, ⟨areaIndex (3,5,7),true,(48217/200000)⟩,
   ⟨areaIndex (3,4,7),true,(46199/250000)⟩, ⟨areaIndex (2,5,7),false,(70557/125000)⟩, ⟨areaIndex (0,5,7),false,(42059/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[251, 8, 34, 23, 334, 21, 332],⟨areaIndex (0,1,7),true,(100871/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[252, 9, 35, 24, 13, 14],⟨areaIndex (3,4,7),false,(428709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[253, 31, 300, 18, 35, 44],⟨areaIndex (1,5,8),true,(1881/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 292, 4, 301, 20, 298, 12],⟨areaIndex (3,4,8),true,(155079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 293, 5, 302, 44, 10],⟨areaIndex (5,8,9),true,(35669/250000)⟩⟩, .regular ⟨.polynomial 42,[12, 294],⟨areaIndex (1,3,5),true,(181873/250000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 295],⟨areaIndex (2,3,5),true,(181873/250000)⟩⟩, .regular ⟨.polynomial 26,[296, 12],⟨areaIndex (2,5,9),true,(700521/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 327, 34],⟨areaIndex (0,1,9),true,(409579/1000000)⟩⟩, .regular ⟨.polynomial 29,[335, 333, 5],⟨areaIndex (0,3,4),true,(341079/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[332, 35, 5],⟨areaIndex (0,5,9),true,(165511/500000)⟩⟩, .regular ⟨.polynomial 31,[324, 11, 18],⟨areaIndex (1,3,8),true,(86773/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(86773/250000)⟩, ⟨areaIndex (0,5,9),true,(165511/500000)⟩, ⟨areaIndex (0,3,4),true,(341079/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(409579/1000000)⟩, ⟨areaIndex (2,5,9),true,(700521/1000000)⟩, ⟨areaIndex (2,3,5),true,(181873/250000)⟩,
   ⟨areaIndex (1,3,5),true,(181873/250000)⟩, ⟨areaIndex (5,8,9),true,(35669/250000)⟩, ⟨areaIndex (3,4,8),true,(155079/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(1881/20000)⟩, ⟨areaIndex (3,4,7),false,(428709/1000000)⟩, ⟨areaIndex (0,1,7),true,(100871/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 32,[9, 12, 301],⟨areaIndex (1,5,7),true,(627/2000)⟩⟩, .regular ⟨.polynomial 33,[311, 14, 302],⟨areaIndex (2,5,7),true,(304289/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[348, 6, 28, 329, 297],⟨areaIndex (1,2,5),true,(110631/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 307, 42, 309, 13],⟨areaIndex (0,3,9),true,(50333/500000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 310, 319, 311, 28],⟨areaIndex (3,5,9),true,(53017/500000)⟩⟩, .regular ⟨.polynomial 5,[10, 306, 315, 25, 27],⟨areaIndex (3,5,8),true,(159583/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[316, 24, 10, 307, 28],⟨areaIndex (5,8,9),true,(142677/1000000)⟩⟩, .regular ⟨.polynomial 9,[12, 338, 2, 43, 322, 342, 295],⟨areaIndex (0,3,7),true,(123047/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 336, 12, 333, 323, 7, 271],⟨areaIndex (1,7,9),true,(22969/200000)⟩⟩, .regular ⟨.polynomial 46,[347, 13, 24, 35, 5, 319, 272],⟨areaIndex (0,8,9),true,(19073/200000)⟩⟩,
   .regular ⟨.polynomial 38,[354, 24, 11, 338, 13, 8, 300],⟨areaIndex (0,2,7),true,(10863/62500)⟩⟩, .regular ⟨.polynomial 39,[8, 315, 15, 336, 338, 31, 301],⟨areaIndex (2,3,7),true,(100421/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(100421/1000000)⟩, ⟨areaIndex (0,2,7),true,(10863/62500)⟩, ⟨areaIndex (0,8,9),true,(19073/200000)⟩,
   ⟨areaIndex (1,7,9),true,(22969/200000)⟩, ⟨areaIndex (0,3,7),true,(123047/1000000)⟩, ⟨areaIndex (5,8,9),true,(142677/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(159583/1000000)⟩, ⟨areaIndex (3,5,9),true,(53017/500000)⟩, ⟨areaIndex (0,3,9),true,(50333/500000)⟩,
   ⟨areaIndex (1,2,5),true,(110631/1000000)⟩, ⟨areaIndex (2,5,7),true,(304289/1000000)⟩, ⟨areaIndex (1,5,7),true,(627/2000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 47,[341, 314, 17, 334, 9, 20, 304],⟨areaIndex (2,4,8),true,(94391/1000000)⟩⟩, .regular ⟨.polynomial 17,[24, 5, 338],⟨areaIndex (0,1,3),true,(417789/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[352, 348, 8],⟨areaIndex (0,3,5),true,(345583/1000000)⟩⟩, .regular ⟨.polynomial 40,[349, 5, 8],⟨areaIndex (0,5,9),true,(165521/500000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 329, 37],⟨areaIndex (2,3,4),true,(378217/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 30, 36],⟨areaIndex (2,3,8),true,(21647/62500)⟩⟩,
   .regular ⟨.polynomial 48,[5, 328, 320],⟨areaIndex (2,4,5),true,(280391/1000000)⟩⟩, .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [354, 41] ⟨areaIndex (0,2,5),true,(125057/1000000)⟩,
   .regular ⟨.polynomial 23,[25],⟨areaIndex (3,4,5),false,(68127/250000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(719609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[317, 36, 353, 11, 318, 315],⟨areaIndex (0,5,7),false,(672943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[318, 37, 354, 12, 3, 311],⟨areaIndex (2,5,7),false,(564453/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(564453/1000000)⟩, ⟨areaIndex (0,5,7),false,(672943/1000000)⟩, ⟨areaIndex (2,3,4),false,(719609/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(68127/250000)⟩, ⟨areaIndex (0,2,5),true,(125057/1000000)⟩, ⟨areaIndex (2,4,5),true,(280391/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(21647/62500)⟩, ⟨areaIndex (2,3,4),true,(378217/1000000)⟩, ⟨areaIndex (0,5,9),true,(165521/500000)⟩,
   ⟨areaIndex (0,3,5),true,(345583/1000000)⟩, ⟨areaIndex (0,1,3),true,(417789/1000000)⟩, ⟨areaIndex (2,4,8),true,(94391/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[319, 38, 355, 13, 26, 7, 330],⟨areaIndex (3,4,7),true,(184861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[320, 39, 356, 14, 10, 30, 20],⟨areaIndex (3,5,7),true,(241109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[321, 40, 357, 15, 364, 8, 41],⟨areaIndex (3,7,8),true,(127663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[322, 41, 358, 16, 11, 31],⟨areaIndex (5,7,9),true,(165453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[322, 22, 362, 366, 359, 332, 0],⟨areaIndex (7,8,9),true,(1573/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[6, 330, 361, 363, 25, 24, 333],⟨areaIndex (3,8,9),true,(4793/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 5, 343, 18, 46, 30, 352],⟨areaIndex (1,7,8),true,(126463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[294, 5, 29, 19, 377, 17, 375],⟨areaIndex (0,1,7),true,(201963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[295, 6, 30, 20, 10, 11],⟨areaIndex (3,4,7),false,(214343/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[296, 27, 343, 15, 30, 39],⟨areaIndex (1,5,8),true,(94059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 335, 47, 344, 17, 341, 9],⟨areaIndex (3,4,8),true,(155127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 336, 48, 345, 39, 7],⟨areaIndex (5,8,9),true,(71339/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(71339/500000)⟩, ⟨areaIndex (3,4,8),true,(155127/1000000)⟩, ⟨areaIndex (1,5,8),true,(94059/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(214343/500000)⟩, ⟨areaIndex (0,1,7),true,(201963/1000000)⟩, ⟨areaIndex (1,7,8),true,(126463/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(4793/50000)⟩, ⟨areaIndex (7,8,9),true,(1573/15625)⟩, ⟨areaIndex (5,7,9),true,(165453/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(127663/1000000)⟩, ⟨areaIndex (3,5,7),true,(241109/1000000)⟩, ⟨areaIndex (3,4,7),true,(184861/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 49,[337, 7],⟨areaIndex (1,5,9),true,(350261/500000)⟩⟩, .regular ⟨.polynomial 25,[10, 338],⟨areaIndex (2,3,5),true,(727513/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[339, 9],⟨areaIndex (2,5,9),true,(350261/500000)⟩⟩, .regular ⟨.polynomial 28,[7, 370, 30],⟨areaIndex (0,1,9),true,(25613/62500)⟩⟩,
   .regular ⟨.polynomial 29,[378, 376, 5],⟨areaIndex (0,3,4),true,(341127/1000000)⟩⟩, .regular ⟨.polynomial 30,[375, 31, 5],⟨areaIndex (0,5,9),true,(331043/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 11, 343],⟨areaIndex (1,5,7),true,(156761/500000)⟩⟩, .regular ⟨.polynomial 1,[389, 4, 23, 370, 338],⟨areaIndex (1,2,5),true,(13829/125000)⟩⟩,
   .regular ⟨.polynomial 45,[3, 348, 36, 350, 11],⟨areaIndex (0,3,9),true,(50349/500000)⟩⟩, .regular ⟨.polynomial 34,[7, 351, 360, 352, 23],⟨areaIndex (3,5,9),true,(2651/25000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 347, 356, 20, 22],⟨areaIndex (3,5,8),true,(159591/1000000)⟩⟩, .regular ⟨.polynomial 35,[357, 19, 8, 348, 23],⟨areaIndex (5,8,9),true,(142679/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(142679/1000000)⟩, ⟨areaIndex (3,5,8),true,(159591/1000000)⟩, ⟨areaIndex (3,5,9),true,(2651/25000)⟩,
   ⟨areaIndex (0,3,9),true,(50349/500000)⟩, ⟨areaIndex (1,2,5),true,(13829/125000)⟩, ⟨areaIndex (1,5,7),true,(156761/500000)⟩,
   ⟨areaIndex (0,5,9),true,(331043/1000000)⟩, ⟨areaIndex (0,3,4),true,(341127/1000000)⟩, ⟨areaIndex (0,1,9),true,(25613/62500)⟩,
   ⟨areaIndex (2,5,9),true,(350261/500000)⟩, ⟨areaIndex (2,3,5),true,(727513/1000000)⟩, ⟨areaIndex (1,5,9),true,(350261/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 9,[10, 379, 2, 37, 363, 383, 336],⟨areaIndex (0,3,7),true,(61537/500000)⟩⟩, .regular ⟨.polynomial 12,[3, 377, 10, 374, 364, 6, 312],⟨areaIndex (1,7,9),true,(3589/31250)⟩⟩,
   .regular ⟨.polynomial 46,[388, 11, 20, 30, 5, 360, 313],⟨areaIndex (0,8,9),true,(9537/100000)⟩⟩, .regular ⟨.polynomial 38,[395, 65, 9, 379, 11, 49, 341],⟨areaIndex (0,2,7),true,(86941/500000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 356, 13, 377, 379, 26, 342],⟨areaIndex (2,3,7),true,(12553/125000)⟩⟩, .regular ⟨.polynomial 17,[21, 4, 378],⟨areaIndex (0,1,3),true,(418037/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[392, 388, 7],⟨areaIndex (0,3,5),true,(345591/1000000)⟩⟩, .regular ⟨.polynomial 40,[389, 4, 7],⟨areaIndex (0,5,9),true,(331049/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 369, 31],⟨areaIndex (2,3,4),true,(75657/200000)⟩⟩, .regular ⟨.polynomial 41,[4, 70, 30],⟨areaIndex (2,3,8),true,(43297/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[353, 72, 389, 6, 17, 1, 364],⟨areaIndex (3,4,7),true,(184881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[354, 73, 390, 7, 4, 21, 13],⟨areaIndex (3,5,7),true,(120559/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(120559/500000)⟩, ⟨areaIndex (3,4,7),true,(184881/1000000)⟩, ⟨areaIndex (2,3,8),true,(43297/125000)⟩,
   ⟨areaIndex (2,3,4),true,(75657/200000)⟩, ⟨areaIndex (0,5,9),true,(331049/1000000)⟩, ⟨areaIndex (0,3,5),true,(345591/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(418037/1000000)⟩, ⟨areaIndex (2,3,7),true,(12553/125000)⟩, ⟨areaIndex (0,2,7),true,(86941/500000)⟩,
   ⟨areaIndex (0,8,9),true,(9537/100000)⟩, ⟨areaIndex (1,7,9),true,(3589/31250)⟩, ⟨areaIndex (0,3,7),true,(61537/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[355, 74, 391, 8, 398, 2, 30],⟨areaIndex (3,7,8),true,(12767/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[324, 1, 59, 8, 407, 7, 405],⟨areaIndex (0,1,7),true,(101023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[38, 363, 75, 372, 5, 369, 3],⟨areaIndex (3,4,8),true,(77571/500000)⟩⟩, .regular ⟨.polynomial 25,[2, 364],⟨areaIndex (2,3,5),true,(4547/6250)⟩⟩,
   .regular ⟨.polynomial 28,[2, 395, 14],⟨areaIndex (0,1,9),true,(204947/500000)⟩⟩, .regular ⟨.polynomial 29,[403, 401, 2],⟨areaIndex (0,3,4),true,(170571/500000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 367, 376, 6, 42],⟨areaIndex (3,5,8),true,(79797/500000)⟩⟩, .regular ⟨.polynomial 38,[411, 81, 11, 395, 2, 65, 357],⟨areaIndex (0,2,7),true,(173909/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[24, 372, 29, 393, 395, 8, 358],⟨areaIndex (2,3,7),true,(4017/40000)⟩⟩, .regular ⟨.polynomial 19,[407, 403, 2],⟨areaIndex (0,3,5),true,(172797/500000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 383, 11],⟨areaIndex (2,3,4),true,(189153/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[366, 85, 402, 3, 5, 0, 377],⟨areaIndex (3,4,7),true,(184887/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(184887/1000000)⟩, ⟨areaIndex (2,3,4),true,(189153/500000)⟩, ⟨areaIndex (0,3,5),true,(172797/500000)⟩,
   ⟨areaIndex (2,3,7),true,(4017/40000)⟩, ⟨areaIndex (0,2,7),true,(173909/1000000)⟩, ⟨areaIndex (3,5,8),true,(79797/500000)⟩,
   ⟨areaIndex (0,3,4),true,(170571/500000)⟩, ⟨areaIndex (0,1,9),true,(204947/500000)⟩, ⟨areaIndex (2,3,5),true,(4547/6250)⟩,
   ⟨areaIndex (3,4,8),true,(77571/500000)⟩, ⟨areaIndex (0,1,7),true,(101023/500000)⟩, ⟨areaIndex (3,7,8),true,(12767/100000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 50,[3, 385, 0],⟨areaIndex (2,3,4),true,(47289/125000)⟩⟩, .regular ⟨.polynomial 24,[0],⟨areaIndex (2,4,5),false,(77711/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(77711/125000)⟩, ⟨areaIndex (2,3,4),true,(47289/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(172797/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(350261/500000)⟩, ⟨areaIndex (2,4,5),false,(77711/125000)⟩,
   ⟨areaIndex (2,5,7),true,(304289/1000000)⟩, ⟨areaIndex (2,5,9),true,(350261/500000)⟩, ⟨areaIndex (3,5,8),true,(79797/500000)⟩]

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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmpppStage1
