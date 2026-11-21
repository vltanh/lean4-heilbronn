module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmpmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((42869/250000),(7689/10000)), ((112247/1000000),(201211/500000)), ((31461/62500),(881577/1000000)), ((634273/1000000),(907/1000)), ((112247/1000000),(42463/62500)), ((634273/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((351533/1000000),(47521/62500)), ((27943/200000),(539401/1000000)), ((353237/1000000),(907/1000)), ((98059/250000),(801157/1000000)), ((71/100),(1)), ((30221/250000),(517247/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(406543/500000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(47312107867/62500000000)⟩,
   ⟨areaIndex (2,4,5),false,(753346661863/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(59574127/62500000)⟩, ⟨areaIndex (2,3,4),false,(851378003/1000000000)⟩,
   ⟨areaIndex (1,4,5),false,(42463/62500)⟩, ⟨areaIndex (1,3,5),false,(989561029/1000000000)⟩, ⟨areaIndex (1,2,4),false,(76933/100000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(196529/250000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (0,1,9),false,(740652705709/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(634273/1000000)⟩, ⟨areaIndex (1,3,4),true,(173175849/500000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(85796097/625000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(112247/1000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (406543/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (47312107867/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (753346661863/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (59574127/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (851378003/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (42463/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989561029/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (76933/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (196529/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (740652705709/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (634273/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (173175849/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (85796097/625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (112247/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 0 1 2 3 5 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 1 3 2 4 5 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 1 3 2 5 7 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 2 3 0 5 7 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 5 0 3 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 4 8 0 2 3 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 8 9 2 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,1,3,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,2,4,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,5,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,1,3) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,7) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (1,2,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,3,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,5) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (3,4,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 0 7 2 3 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 5 0 1 3 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 5 1 3 4 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 4 8 0 2 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 4 8 1 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 9 0 1 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,2,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,3,4,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,2,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 7 9 0 2 3 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,1,9) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,3,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,2,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[31, 26, 30, 27, 3],⟨areaIndex (2,3,7),true,(30029/250000)⟩⟩, .regular ⟨.polynomial 1,[53, 35, 46, 40, 14],⟨areaIndex (2,3,8),true,(109753/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 23, 46, 38, 8],⟨areaIndex (0,3,5),true,(99551/1000000)⟩⟩, .regular ⟨.polynomial 3,[20, 60, 28, 59, 1, 57, 7],⟨areaIndex (0,1,8),true,(50723/500000)⟩⟩,
   .regular ⟨.polynomial 4,[32, 39, 30, 41, 31, 40, 13],⟨areaIndex (4,5,7),true,(42199/250000)⟩⟩, .regular ⟨.polynomial 5,[31, 39, 29, 41, 30, 40, 14],⟨areaIndex (5,7,8),true,(67423/500000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 35, 46, 36, 47, 5, 17],⟨areaIndex (5,7,9),true,(94719/1000000)⟩⟩, .regular ⟨.polynomial 7,[54, 33, 27, 58, 53, 35, 11],⟨areaIndex (0,4,7),true,(61139/500000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 22, 37, 51, 56, 27, 18],⟨areaIndex (2,4,8),true,(126111/1000000)⟩⟩, .regular ⟨.polynomial 9,[30, 31, 37, 24, 39, 23, 14],⟨areaIndex (5,8,9),true,(29111/250000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 55, 44],⟨areaIndex (0,1,3),true,(143723/500000)⟩⟩, .regular ⟨.polynomial 11,[61, 3, 38],⟨areaIndex (0,2,4),true,(154139/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(154139/500000)⟩, ⟨areaIndex (0,1,3),true,(143723/500000)⟩, ⟨areaIndex (5,8,9),true,(29111/250000)⟩,
   ⟨areaIndex (2,4,8),true,(126111/1000000)⟩, ⟨areaIndex (0,4,7),true,(61139/500000)⟩, ⟨areaIndex (5,7,9),true,(94719/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(67423/500000)⟩, ⟨areaIndex (4,5,7),true,(42199/250000)⟩, ⟨areaIndex (0,1,8),true,(50723/500000)⟩,
   ⟨areaIndex (0,3,5),true,(99551/1000000)⟩, ⟨areaIndex (2,3,8),true,(109753/1000000)⟩, ⟨areaIndex (2,3,7),true,(30029/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 47, 11],⟨areaIndex (1,2,3),true,(76529/250000)⟩⟩, .regular ⟨.polynomial 13,[11, 4, 32],⟨areaIndex (2,3,4),true,(10277/31250)⟩⟩,
   .regular ⟨.polynomial 14,[41, 40, 9],⟨areaIndex (2,4,5),true,(88699/250000)⟩⟩, .regular ⟨.polynomial 15,[41, 39, 9],⟨areaIndex (2,5,8),true,(160423/500000)⟩⟩,
   .regular ⟨.polynomial 16,[42, 39, 9],⟨areaIndex (2,5,9),true,(280719/1000000)⟩⟩, .regular ⟨.polynomial 17,[34, 33, 11],⟨areaIndex (3,5,7),true,(160423/500000)⟩⟩,
   .regular ⟨.polynomial 18,[35, 33, 8],⟨areaIndex (3,5,9),true,(75611/250000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(76529/250000)⟩⟩,
   .regular ⟨.polynomial 20,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (2,4,5),false,(20973/31250)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (2,3,4),false,(161301/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[36, 57, 68, 19, 75, 10],⟨areaIndex (2,3,8),true,(28203/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(28203/250000)⟩, ⟨areaIndex (2,3,4),false,(161301/250000)⟩, ⟨areaIndex (2,4,5),false,(20973/31250)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(76529/250000)⟩, ⟨areaIndex (3,5,9),true,(75611/250000)⟩,
   ⟨areaIndex (3,5,7),true,(160423/500000)⟩, ⟨areaIndex (2,5,9),true,(280719/1000000)⟩, ⟨areaIndex (2,5,8),true,(160423/500000)⟩,
   ⟨areaIndex (2,4,5),true,(88699/250000)⟩, ⟨areaIndex (2,3,4),true,(10277/31250)⟩, ⟨areaIndex (1,2,3),true,(76529/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[35, 23, 70, 74, 68, 9, 45],⟨areaIndex (4,5,7),true,(175009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[36, 1, 70, 74, 69, 10, 46],⟨areaIndex (4,5,8),true,(7521/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[35, 25, 61, 64, 81, 14, 73],⟨areaIndex (0,4,7),true,(14187/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[36, 26, 62, 65, 81, 78, 24],⟨areaIndex (0,5,7),true,(93877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[7, 45, 12, 4, 85, 17, 82],⟨areaIndex (0,1,8),true,(20223/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 55, 56, 40, 76, 26],⟨areaIndex (0,3,7),false,(305497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 5, 56, 57, 16, 60],⟨areaIndex (2,3,7),true,(141739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 6, 57, 58, 10, 52],⟨areaIndex (3,5,7),false,(321373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 7, 58, 59, 61, 50, 13],⟨areaIndex (3,7,9),true,(147797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[35, 26, 56, 59, 90, 87, 86],⟨areaIndex (0,1,7),true,(2317/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[36, 27, 57, 60, 25, 8, 48],⟨areaIndex (4,7,8),true,(100501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[36, 49, 50, 54, 87, 23, 83],⟨areaIndex (0,2,8),true,(67707/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(67707/200000)⟩, ⟨areaIndex (4,7,8),true,(100501/1000000)⟩, ⟨areaIndex (0,1,7),true,(2317/20000)⟩,
   ⟨areaIndex (3,7,9),true,(147797/1000000)⟩, ⟨areaIndex (3,5,7),false,(321373/500000)⟩, ⟨areaIndex (2,3,7),true,(141739/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(305497/500000)⟩, ⟨areaIndex (0,1,8),true,(20223/125000)⟩, ⟨areaIndex (0,5,7),true,(93877/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(14187/100000)⟩, ⟨areaIndex (4,5,8),true,(7521/62500)⟩, ⟨areaIndex (4,5,7),true,(175009/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[37, 50, 51, 55, 82, 9, 76],⟨areaIndex (0,7,8),true,(124473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[38, 51, 52, 56, 67, 22, 20],⟨areaIndex (2,5,8),true,(346027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[39, 52, 53, 57, 7, 65, 61],⟨areaIndex (2,7,8),true,(99531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[40, 53, 54, 58, 21, 14, 32],⟨areaIndex (5,7,8),true,(6789/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[8, 0, 56, 57, 70, 9],⟨areaIndex (2,3,8),true,(30231/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[9, 1, 57, 58, 70, 24, 64],⟨areaIndex (2,8,9),true,(120161/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 58],⟨areaIndex (0,2,3),true,(699381/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 59],⟨areaIndex (2,3,5),true,(699381/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 89, 78],⟨areaIndex (0,1,3),true,(43473/125000)⟩⟩, .regular ⟨.polynomial 25,[90, 8, 61],⟨areaIndex (0,3,7),true,(310473/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[84, 81, 15],⟨areaIndex (1,2,3),true,(327739/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 38, 66],⟨areaIndex (2,3,4),true,(68007/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(68007/200000)⟩, ⟨areaIndex (1,2,3),true,(327739/1000000)⟩, ⟨areaIndex (0,3,7),true,(310473/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(43473/125000)⟩, ⟨areaIndex (2,3,5),true,(699381/1000000)⟩, ⟨areaIndex (0,2,3),true,(699381/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(120161/1000000)⟩, ⟨areaIndex (2,3,8),true,(30231/250000)⟩, ⟨areaIndex (5,7,8),true,(6789/50000)⟩,
   ⟨areaIndex (2,7,8),true,(99531/1000000)⟩, ⟨areaIndex (2,5,8),true,(346027/1000000)⟩, ⟨areaIndex (0,7,8),true,(124473/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[75, 74, 23],⟨areaIndex (2,4,5),true,(361009/1000000)⟩⟩, .regular ⟨.polynomial 29,[68, 65, 14],⟨areaIndex (3,4,7),true,(286501/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 76, 6, 77, 28],⟨areaIndex (2,3,7),true,(4501/31250)⟩⟩, .regular ⟨.polynomial 30,[8, 67, 96, 0, 21],⟨areaIndex (2,3,8),true,(16047/125000)⟩⟩,
   .regular ⟨.polynomial 31,[106, 8, 49, 32, 59],⟨areaIndex (0,2,5),true,(24131/250000)⟩⟩, .regular ⟨.polynomial 32,[0, 74, 97, 9, 31],⟨areaIndex (0,3,5),true,(110289/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 26, 75, 104, 5, 8, 33],⟨areaIndex (0,4,7),true,(84153/500000)⟩⟩, .regular ⟨.polynomial 4,[6, 90, 81, 92, 82, 91, 64],⟨areaIndex (4,5,7),true,(89893/500000)⟩⟩,
   .regular ⟨.polynomial 5,[82, 90, 17, 92, 18, 91, 65],⟨areaIndex (5,7,8),true,(149797/1000000)⟩⟩, .regular ⟨.polynomial 34,[12, 19, 91, 4, 102, 37, 36],⟨areaIndex (0,1,8),true,(173967/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[95, 84, 8, 38, 93, 9, 37],⟨areaIndex (1,4,7),true,(6769/40000)⟩⟩, .regular ⟨.polynomial 36,[16, 33, 5, 50, 6, 78, 38],⟨areaIndex (0,4,8),true,(59011/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(59011/500000)⟩, ⟨areaIndex (1,4,7),true,(6769/40000)⟩, ⟨areaIndex (0,1,8),true,(173967/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(149797/1000000)⟩, ⟨areaIndex (4,5,7),true,(89893/500000)⟩, ⟨areaIndex (0,4,7),true,(84153/500000)⟩,
   ⟨areaIndex (0,3,5),true,(110289/1000000)⟩, ⟨areaIndex (0,2,5),true,(24131/250000)⟩, ⟨areaIndex (2,3,8),true,(16047/125000)⟩,
   ⟨areaIndex (2,3,7),true,(4501/31250)⟩, ⟨areaIndex (3,4,7),true,(286501/1000000)⟩, ⟨areaIndex (2,4,5),true,(361009/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[17, 74, 89, 0, 108, 79, 70],⟨areaIndex (2,4,8),true,(129707/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 35, 97, 0, 41, 80, 40],⟨areaIndex (1,4,8),true,(6623/40000)⟩⟩,
   .regular ⟨.polynomial 38,[98, 102, 8, 94, 116, 29, 75],⟨areaIndex (5,7,9),true,(100657/1000000)⟩⟩, .regular ⟨.polynomial 9,[84, 21, 14, 78, 19, 77, 40],⟨areaIndex (5,8,9),true,(34033/200000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 109, 98],⟨areaIndex (0,1,3),true,(359967/1000000)⟩⟩, .regular ⟨.polynomial 11,[115, 10, 92],⟨areaIndex (0,2,4),true,(177153/500000)⟩⟩,
   .regular ⟨.polynomial 12,[104, 101, 15],⟨areaIndex (1,2,3),true,(20627/62500)⟩⟩, .regular ⟨.polynomial 39,[105, 8, 94],⟨areaIndex (1,2,4),true,(14209/40000)⟩⟩,
   .regular ⟨.polynomial 40,[102, 6, 87],⟨areaIndex (1,3,4),true,(14063/40000)⟩⟩, .regular ⟨.polynomial 13,[17, 8, 88],⟨areaIndex (2,3,4),true,(351083/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[97, 96, 14],⟨areaIndex (2,4,5),true,(182893/500000)⟩⟩, .regular ⟨.polynomial 16,[97, 94, 8],⟨areaIndex (2,5,9),true,(286657/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(286657/1000000)⟩, ⟨areaIndex (2,4,5),true,(182893/500000)⟩, ⟨areaIndex (2,3,4),true,(351083/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(14063/40000)⟩, ⟨areaIndex (1,2,4),true,(14209/40000)⟩, ⟨areaIndex (1,2,3),true,(20627/62500)⟩,
   ⟨areaIndex (0,2,4),true,(177153/500000)⟩, ⟨areaIndex (0,1,3),true,(359967/1000000)⟩, ⟨areaIndex (5,8,9),true,(34033/200000)⟩,
   ⟨areaIndex (5,7,9),true,(100657/1000000)⟩, ⟨areaIndex (1,4,8),true,(6623/40000)⟩, ⟨areaIndex (2,4,8),true,(129707/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[89, 88, 15],⟨areaIndex (3,5,7),true,(335797/1000000)⟩⟩, .regular ⟨.polynomial 18,[90, 88, 9],⟨areaIndex (3,5,9),true,(71233/200000)⟩⟩,
   .regular ⟨.polynomial 19,[7],⟨areaIndex (1,2,5),true,(20627/62500)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(648917/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,4),false,(317107/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[89, 109, 117, 43, 17, 15, 91],⟨areaIndex (4,7,8),true,(52627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[89, 27, 32, 128, 122, 7, 99],⟨areaIndex (4,5,7),true,(188091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[90, 27, 124, 43, 123, 8, 100],⟨areaIndex (4,5,8),true,(121483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[89, 29, 115, 118, 134, 27, 26],⟨areaIndex (0,5,7),true,(95789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[60, 8, 107, 30, 138, 16, 135],⟨areaIndex (0,1,7),true,(120373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[61, 99, 44, 30, 139, 17, 136],⟨areaIndex (0,1,8),true,(194849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 109, 110, 94, 130, 29],⟨areaIndex (0,3,7),false,(14997/25000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(14997/25000)⟩, ⟨areaIndex (0,1,8),true,(194849/1000000)⟩, ⟨areaIndex (0,1,7),true,(120373/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(95789/1000000)⟩, ⟨areaIndex (4,5,8),true,(121483/1000000)⟩, ⟨areaIndex (4,5,7),true,(188091/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(52627/500000)⟩, ⟨areaIndex (2,3,4),false,(317107/500000)⟩, ⟨areaIndex (2,4,5),false,(648917/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(20627/62500)⟩, ⟨areaIndex (3,5,9),true,(71233/200000)⟩, ⟨areaIndex (3,5,7),true,(335797/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 110, 111, 16, 9],⟨areaIndex (1,2,7),true,(3069/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 111, 112, 15, 41],⟨areaIndex (2,3,7),true,(150547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 112, 113, 65, 107],⟨areaIndex (3,5,7),false,(633697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 113, 114, 116, 105, 13],⟨areaIndex (3,7,9),true,(39343/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[89, 102, 103, 107, 45, 22, 136],⟨areaIndex (0,2,8),true,(21589/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[90, 103, 104, 108, 45, 18, 17],⟨areaIndex (2,5,8),true,(44071/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[91, 104, 105, 109, 4, 117, 113],⟨areaIndex (2,7,8),true,(100711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 34, 107, 108, 120, 19, 114],⟨areaIndex (2,8,9),true,(6071/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[92, 28, 107, 109, 46, 11, 132],⟨areaIndex (0,7,8),true,(8677/62500)⟩⟩, .regular ⟨.polynomial 22,[2, 109],⟨areaIndex (0,2,3),true,(700561/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 110],⟨areaIndex (2,3,5),true,(700561/1000000)⟩⟩, .regular ⟨.polynomial 24,[12, 140, 129],⟨areaIndex (0,1,3),true,(380849/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(380849/1000000)⟩, ⟨areaIndex (2,3,5),true,(700561/1000000)⟩, ⟨areaIndex (0,2,3),true,(700561/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(8677/62500)⟩, ⟨areaIndex (2,8,9),true,(6071/50000)⟩, ⟨areaIndex (2,7,8),true,(100711/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(44071/125000)⟩, ⟨areaIndex (0,2,8),true,(21589/62500)⟩, ⟨areaIndex (3,7,9),true,(39343/250000)⟩,
   ⟨areaIndex (3,5,7),false,(633697/1000000)⟩, ⟨areaIndex (2,3,7),true,(150547/1000000)⟩, ⟨areaIndex (1,2,7),true,(3069/31250)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[141, 3, 112],⟨areaIndex (0,3,7),true,(10151/31250)⟩⟩, .regular ⟨.polynomial 26,[12, 132, 11],⟨areaIndex (1,2,3),true,(68351/200000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 39, 125],⟨areaIndex (1,2,4),true,(360433/1000000)⟩⟩, .regular ⟨.polynomial 28,[126, 125, 20],⟨areaIndex (2,4,5),true,(374091/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[119, 116, 22],⟨areaIndex (3,4,7),true,(145627/500000)⟩⟩, .regular ⟨.polynomial 42,[2, 127, 26, 128, 25],⟨areaIndex (1,2,7),true,(49477/500000)⟩⟩,
   .regular ⟨.polynomial 0,[32, 128, 7, 129, 26],⟨areaIndex (2,3,7),true,(150717/1000000)⟩⟩, .regular ⟨.polynomial 43,[113, 26, 150, 132, 9],⟨areaIndex (3,4,9),false,(173361/250000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 120, 149, 1, 20],⟨areaIndex (2,3,8),true,(65987/500000)⟩⟩, .regular ⟨.polynomial 31,[159, 10, 51, 30, 112],⟨areaIndex (0,2,5),true,(51311/500000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 127, 150, 11, 30],⟨areaIndex (0,3,5),true,(28777/250000)⟩⟩, .regular ⟨.polynomial 5,[133, 141, 16, 143, 17, 142, 116],⟨areaIndex (5,7,8),true,(18969/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(18969/125000)⟩, ⟨areaIndex (0,3,5),true,(28777/250000)⟩, ⟨areaIndex (0,2,5),true,(51311/500000)⟩,
   ⟨areaIndex (2,3,8),true,(65987/500000)⟩, ⟨areaIndex (3,4,9),false,(173361/250000)⟩, ⟨areaIndex (2,3,7),true,(150717/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(49477/500000)⟩, ⟨areaIndex (3,4,7),true,(145627/500000)⟩, ⟨areaIndex (2,4,5),true,(374091/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(360433/1000000)⟩, ⟨areaIndex (1,2,3),true,(68351/200000)⟩, ⟨areaIndex (0,3,7),true,(10151/31250)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[155, 134, 7, 2, 11, 8, 87],⟨areaIndex (0,4,7),true,(36201/200000)⟩⟩, .regular ⟨.polynomial 35,[40, 135, 8, 34, 144, 9, 88],⟨areaIndex (1,4,7),true,(36077/200000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 30, 3, 49, 4, 129, 89],⟨areaIndex (0,4,8),true,(7551/62500)⟩⟩, .regular ⟨.polynomial 8,[17, 125, 140, 0, 159, 130, 121],⟨areaIndex (2,4,8),true,(65089/500000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 32, 148, 0, 37, 131, 91],⟨areaIndex (1,4,8),true,(170649/1000000)⟩⟩, .regular ⟨.polynomial 44,[18, 153, 6, 136, 7, 25, 124],⟨areaIndex (5,7,9),true,(103303/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[135, 22, 14, 129, 19, 128, 37],⟨areaIndex (5,8,9),true,(175389/1000000)⟩⟩, .regular ⟨.polynomial 11,[165, 6, 142],⟨areaIndex (0,2,4),true,(73401/200000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 151, 13],⟨areaIndex (1,2,3),true,(342671/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 7, 144],⟨areaIndex (1,2,4),true,(372339/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[152, 5, 137],⟨areaIndex (1,3,4),true,(356649/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 7, 138],⟨areaIndex (2,3,4),true,(22197/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(22197/62500)⟩, ⟨areaIndex (1,3,4),true,(356649/1000000)⟩, ⟨areaIndex (1,2,4),true,(372339/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(342671/1000000)⟩, ⟨areaIndex (0,2,4),true,(73401/200000)⟩, ⟨areaIndex (5,8,9),true,(175389/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(103303/1000000)⟩, ⟨areaIndex (1,4,8),true,(170649/1000000)⟩, ⟨areaIndex (2,4,8),true,(65089/500000)⟩,
   ⟨areaIndex (0,4,8),true,(7551/62500)⟩, ⟨areaIndex (1,4,7),true,(36077/200000)⟩, ⟨areaIndex (0,4,7),true,(36201/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 16,[146, 143, 6],⟨areaIndex (2,5,9),true,(289303/1000000)⟩⟩, .regular ⟨.polynomial 17,[138, 137, 13],⟨areaIndex (3,5,7),true,(42219/125000)⟩⟩,
   .regular ⟨.polynomial 18,[139, 137, 7],⟨areaIndex (3,5,9),true,(361389/1000000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(342671/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(40303/62500)⟩⟩, .regular ⟨.polynomial 21,[25],⟨areaIndex (2,3,4),false,(625909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[138, 158, 166, 44, 15, 13, 140],⟨areaIndex (4,7,8),true,(53121/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[138, 24, 30, 177, 171, 27, 148],⟨areaIndex (4,5,7),true,(97759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[139, 23, 173, 39, 172, 28, 149],⟨areaIndex (4,5,8),true,(122351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[138, 26, 164, 27, 183, 23, 22],⟨areaIndex (0,5,7),true,(97441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[109, 8, 156, 27, 187, 34, 184],⟨areaIndex (0,1,7),true,(61257/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[110, 148, 41, 26, 188, 35, 185],⟨areaIndex (0,1,8),true,(51223/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(51223/250000)⟩, ⟨areaIndex (0,1,7),true,(61257/500000)⟩, ⟨areaIndex (0,5,7),true,(97441/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(122351/1000000)⟩, ⟨areaIndex (4,5,7),true,(97759/500000)⟩, ⟨areaIndex (4,7,8),true,(53121/500000)⟩,
   ⟨areaIndex (2,3,4),false,(625909/1000000)⟩, ⟨areaIndex (2,4,5),false,(40303/62500)⟩, ⟨areaIndex (1,2,5),true,(342671/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(361389/1000000)⟩, ⟨areaIndex (3,5,7),true,(42219/125000)⟩, ⟨areaIndex (2,5,9),true,(289303/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 158, 159, 143, 179, 25],⟨areaIndex (0,3,7),false,(11947/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 159, 160, 15, 9],⟨areaIndex (1,2,7),true,(51559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 160, 161, 14, 39],⟨areaIndex (2,3,7),true,(76127/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 161, 162, 114, 156],⟨areaIndex (3,5,7),false,(631973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 162, 163, 165, 154, 13],⟨areaIndex (3,7,9),true,(158531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[33, 151, 152, 156, 43, 21, 185],⟨areaIndex (0,2,8),true,(347339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[34, 152, 153, 157, 43, 38, 17],⟨areaIndex (2,5,8),true,(355829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[35, 153, 154, 158, 4, 166, 162],⟨areaIndex (2,7,8),true,(50473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 32, 156, 157, 169, 19, 163],⟨areaIndex (2,8,9),true,(121887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[141, 26, 156, 158, 44, 11, 181],⟨areaIndex (0,7,8),true,(28703/200000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 158],⟨areaIndex (0,2,3),true,(175199/250000)⟩⟩, .regular ⟨.polynomial 23,[3, 159],⟨areaIndex (2,3,5),true,(175199/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(175199/250000)⟩, ⟨areaIndex (0,2,3),true,(175199/250000)⟩, ⟨areaIndex (0,7,8),true,(28703/200000)⟩,
   ⟨areaIndex (2,8,9),true,(121887/1000000)⟩, ⟨areaIndex (2,7,8),true,(50473/500000)⟩, ⟨areaIndex (2,5,8),true,(355829/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(347339/1000000)⟩, ⟨areaIndex (3,7,9),true,(158531/1000000)⟩, ⟨areaIndex (3,5,7),false,(631973/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(76127/500000)⟩, ⟨areaIndex (1,2,7),true,(51559/500000)⟩, ⟨areaIndex (0,3,7),false,(11947/20000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 24,[12, 189, 178],⟨areaIndex (0,1,3),true,(97723/250000)⟩⟩, .regular ⟨.polynomial 25,[190, 3, 161],⟨areaIndex (0,3,7),true,(65903/200000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 181, 11],⟨areaIndex (1,2,3),true,(87093/250000)⟩⟩, .regular ⟨.polynomial 41,[13, 37, 174],⟨areaIndex (1,2,4),true,(376503/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[175, 174, 20],⟨areaIndex (2,4,5),true,(190759/500000)⟩⟩, .regular ⟨.polynomial 29,[168, 165, 22],⟨areaIndex (3,4,7),true,(146121/500000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 176, 26, 177, 25],⟨areaIndex (1,2,7),true,(103719/1000000)⟩⟩, .regular ⟨.polynomial 0,[31, 177, 7, 178, 26],⟨areaIndex (2,3,7),true,(4759/31250)⟩⟩,
   .regular ⟨.polynomial 43,[162, 26, 199, 181, 9],⟨areaIndex (3,4,9),false,(136779/200000)⟩⟩, .regular ⟨.polynomial 30,[10, 169, 198, 1, 20],⟨areaIndex (2,3,8),true,(66407/500000)⟩⟩,
   .regular ⟨.polynomial 31,[208, 10, 47, 30, 161],⟨areaIndex (0,2,5),true,(105721/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 176, 199, 11, 30],⟨areaIndex (0,3,5),true,(23263/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(23263/200000)⟩, ⟨areaIndex (0,2,5),true,(105721/1000000)⟩, ⟨areaIndex (2,3,8),true,(66407/500000)⟩,
   ⟨areaIndex (3,4,9),false,(136779/200000)⟩, ⟨areaIndex (2,3,7),true,(4759/31250)⟩, ⟨areaIndex (1,2,7),true,(103719/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(146121/500000)⟩, ⟨areaIndex (2,4,5),true,(190759/500000)⟩, ⟨areaIndex (1,2,4),true,(376503/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(87093/250000)⟩, ⟨areaIndex (0,3,7),true,(65903/200000)⟩, ⟨areaIndex (0,1,3),true,(97723/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 5,[182, 190, 16, 192, 17, 191, 165],⟨areaIndex (5,7,8),true,(38101/250000)⟩⟩, .regular ⟨.polynomial 7,[204, 183, 7, 2, 11, 8, 136],⟨areaIndex (0,4,7),true,(37349/200000)⟩⟩,
   .regular ⟨.polynomial 35,[39, 184, 8, 34, 193, 9, 137],⟨areaIndex (1,4,7),true,(186099/1000000)⟩⟩, .regular ⟨.polynomial 36,[16, 30, 3, 47, 4, 178, 138],⟨areaIndex (0,4,8),true,(122069/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 174, 189, 0, 208, 179, 170],⟨areaIndex (2,4,8),true,(65177/500000)⟩⟩, .regular ⟨.polynomial 37,[14, 32, 197, 0, 37, 180, 140],⟨areaIndex (1,4,8),true,(173287/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 202, 6, 185, 7, 25, 173],⟨areaIndex (5,7,9),true,(104139/1000000)⟩⟩, .regular ⟨.polynomial 9,[184, 22, 14, 178, 19, 177, 37],⟨areaIndex (5,8,9),true,(44731/250000)⟩⟩,
   .regular ⟨.polynomial 11,[214, 6, 191],⟨areaIndex (0,2,4),true,(74549/200000)⟩⟩, .regular ⟨.polynomial 12,[14, 200, 13],⟨areaIndex (1,2,3),true,(349007/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 7, 193],⟨areaIndex (1,2,4),true,(191409/500000)⟩⟩, .regular ⟨.polynomial 40,[201, 5, 186],⟨areaIndex (1,3,4),true,(359287/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(359287/1000000)⟩, ⟨areaIndex (1,2,4),true,(191409/500000)⟩, ⟨areaIndex (1,2,3),true,(349007/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(74549/200000)⟩, ⟨areaIndex (5,8,9),true,(44731/250000)⟩, ⟨areaIndex (5,7,9),true,(104139/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(173287/1000000)⟩, ⟨areaIndex (2,4,8),true,(65177/500000)⟩, ⟨areaIndex (0,4,8),true,(122069/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(186099/1000000)⟩, ⟨areaIndex (0,4,7),true,(37349/200000)⟩, ⟨areaIndex (5,7,8),true,(38101/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 13,[14, 7, 187],⟨areaIndex (2,3,4),true,(44521/125000)⟩⟩, .regular ⟨.polynomial 16,[195, 192, 6],⟨areaIndex (2,5,9),true,(290139/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[187, 186, 13],⟨areaIndex (3,5,7),true,(84601/250000)⟩⟩, .regular ⟨.polynomial 18,[188, 186, 7],⟨areaIndex (3,5,9),true,(91231/250000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(349007/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(80479/125000)⟩⟩,
   .regular ⟨.polynomial 21,[25],⟨areaIndex (2,3,4),false,(309241/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[187, 207, 215, 44, 15, 13, 189],⟨areaIndex (4,7,8),true,(106731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[187, 24, 30, 226, 220, 27, 197],⟨areaIndex (4,5,7),true,(199743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[188, 23, 222, 39, 221, 28, 198],⟨areaIndex (4,5,8),true,(61563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[187, 26, 213, 27, 232, 23, 22],⟨areaIndex (0,5,7),true,(98189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[158, 8, 205, 27, 236, 34, 233],⟨areaIndex (0,1,7),true,(15443/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(15443/125000)⟩, ⟨areaIndex (0,5,7),true,(98189/1000000)⟩, ⟨areaIndex (4,5,8),true,(61563/500000)⟩,
   ⟨areaIndex (4,5,7),true,(199743/1000000)⟩, ⟨areaIndex (4,7,8),true,(106731/1000000)⟩, ⟨areaIndex (2,3,4),false,(309241/500000)⟩,
   ⟨areaIndex (2,4,5),false,(80479/125000)⟩, ⟨areaIndex (1,2,5),true,(349007/1000000)⟩, ⟨areaIndex (3,5,9),true,(91231/250000)⟩,
   ⟨areaIndex (3,5,7),true,(84601/250000)⟩, ⟨areaIndex (2,5,9),true,(290139/1000000)⟩, ⟨areaIndex (2,3,4),true,(44521/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[159, 197, 41, 26, 237, 35, 234],⟨areaIndex (0,1,8),true,(209867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 207, 208, 192, 228, 25],⟨areaIndex (0,3,7),false,(596713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 208, 209, 15, 9],⟨areaIndex (1,2,7),true,(10571/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 209, 210, 14, 39],⟨areaIndex (2,3,7),true,(6107/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 210, 211, 163, 205],⟨areaIndex (3,5,7),false,(631539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 211, 212, 214, 203, 13],⟨areaIndex (3,7,9),true,(79573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[33, 200, 201, 205, 43, 21, 234],⟨areaIndex (0,2,8),true,(174553/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[34, 201, 202, 206, 43, 38, 17],⟨areaIndex (2,5,8),true,(44801/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[35, 202, 203, 207, 4, 215, 211],⟨areaIndex (2,7,8),true,(50557/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 32, 205, 206, 218, 19, 212],⟨areaIndex (2,8,9),true,(12203/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[190, 26, 205, 207, 44, 11, 230],⟨areaIndex (0,7,8),true,(145639/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 207],⟨areaIndex (0,2,3),true,(175241/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(175241/250000)⟩, ⟨areaIndex (0,7,8),true,(145639/1000000)⟩, ⟨areaIndex (2,8,9),true,(12203/100000)⟩,
   ⟨areaIndex (2,7,8),true,(50557/500000)⟩, ⟨areaIndex (2,5,8),true,(44801/125000)⟩, ⟨areaIndex (0,2,8),true,(174553/500000)⟩,
   ⟨areaIndex (3,7,9),true,(79573/500000)⟩, ⟨areaIndex (3,5,7),false,(631539/1000000)⟩, ⟨areaIndex (2,3,7),true,(6107/40000)⟩,
   ⟨areaIndex (1,2,7),true,(10571/100000)⟩, ⟨areaIndex (0,3,7),false,(596713/1000000)⟩, ⟨areaIndex (0,1,8),true,(209867/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 23,[3, 208],⟨areaIndex (2,3,5),true,(175241/250000)⟩⟩, .regular ⟨.polynomial 24,[12, 238, 227],⟨areaIndex (0,1,3),true,(395867/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[239, 3, 210],⟨areaIndex (0,3,7),true,(331639/1000000)⟩⟩, .regular ⟨.polynomial 26,[12, 230, 11],⟨areaIndex (1,2,3),true,(70277/200000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 37, 223],⟨areaIndex (1,2,4),true,(384809/1000000)⟩⟩, .regular ⟨.polynomial 28,[224, 223, 20],⟨areaIndex (2,4,5),true,(385743/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[217, 214, 22],⟨areaIndex (3,4,7),true,(292731/1000000)⟩⟩, .regular ⟨.polynomial 42,[2, 225, 26, 226, 25],⟨areaIndex (1,2,7),true,(105997/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[31, 226, 7, 227, 26],⟨areaIndex (2,3,7),true,(1527/10000)⟩⟩, .regular ⟨.polynomial 43,[211, 26, 248, 230, 9],⟨areaIndex (3,4,9),false,(337701/500000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 218, 247, 1, 20],⟨areaIndex (2,3,8),true,(66523/500000)⟩⟩, .regular ⟨.polynomial 31,[257, 10, 47, 30, 210],⟨areaIndex (0,2,5),true,(1069/10000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(1069/10000)⟩, ⟨areaIndex (2,3,8),true,(66523/500000)⟩, ⟨areaIndex (3,4,9),false,(337701/500000)⟩,
   ⟨areaIndex (2,3,7),true,(1527/10000)⟩, ⟨areaIndex (1,2,7),true,(105997/1000000)⟩, ⟨areaIndex (3,4,7),true,(292731/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(385743/1000000)⟩, ⟨areaIndex (1,2,4),true,(384809/1000000)⟩, ⟨areaIndex (1,2,3),true,(70277/200000)⟩,
   ⟨areaIndex (0,3,7),true,(331639/1000000)⟩, ⟨areaIndex (0,1,3),true,(395867/1000000)⟩, ⟨areaIndex (2,3,5),true,(175241/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 32,[0, 225, 248, 11, 30],⟨areaIndex (0,3,5),true,(58347/500000)⟩⟩, .regular ⟨.polynomial 5,[231, 239, 16, 241, 17, 240, 214],⟨areaIndex (5,7,8),true,(152903/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[253, 232, 7, 2, 11, 8, 185],⟨areaIndex (0,4,7),true,(189621/1000000)⟩⟩, .regular ⟨.polynomial 35,[39, 233, 8, 34, 242, 9, 186],⟨areaIndex (1,4,7),true,(189033/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 30, 3, 47, 4, 227, 187],⟨areaIndex (0,4,8),true,(15361/125000)⟩⟩, .regular ⟨.polynomial 8,[17, 223, 238, 0, 257, 228, 219],⟨areaIndex (2,4,8),true,(13047/100000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 32, 246, 0, 37, 229, 189],⟨areaIndex (1,4,8),true,(6989/40000)⟩⟩, .regular ⟨.polynomial 44,[18, 251, 6, 234, 7, 25, 222],⟨areaIndex (5,7,9),true,(653/6250)⟩⟩,
   .regular ⟨.polynomial 9,[233, 22, 14, 227, 19, 226, 37],⟨areaIndex (5,8,9),true,(36351/200000)⟩⟩, .regular ⟨.polynomial 11,[263, 6, 240],⟨areaIndex (0,2,4),true,(375621/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 249, 13],⟨areaIndex (1,2,3),true,(351697/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 7, 242],⟨areaIndex (1,2,4),true,(38803/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(38803/100000)⟩, ⟨areaIndex (1,2,3),true,(351697/1000000)⟩, ⟨areaIndex (0,2,4),true,(375621/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(36351/200000)⟩, ⟨areaIndex (5,7,9),true,(653/6250)⟩, ⟨areaIndex (1,4,8),true,(6989/40000)⟩,
   ⟨areaIndex (2,4,8),true,(13047/100000)⟩, ⟨areaIndex (0,4,8),true,(15361/125000)⟩, ⟨areaIndex (1,4,7),true,(189033/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(189621/1000000)⟩, ⟨areaIndex (5,7,8),true,(152903/1000000)⟩, ⟨areaIndex (0,3,5),true,(58347/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[250, 5, 235],⟨areaIndex (1,3,4),true,(14429/40000)⟩⟩, .regular ⟨.polynomial 13,[14, 7, 236],⟨areaIndex (2,3,4),true,(89129/250000)⟩⟩,
   .regular ⟨.polynomial 16,[244, 241, 6],⟨areaIndex (2,5,9),true,(3631/12500)⟩⟩, .regular ⟨.polynomial 17,[236, 235, 13],⟨areaIndex (3,5,7),true,(338903/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[237, 235, 7],⟨areaIndex (3,5,9),true,(73551/200000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(351697/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(160871/250000)⟩⟩, .regular ⟨.polynomial 21,[25],⟨areaIndex (2,3,4),false,(614257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[236, 256, 264, 44, 15, 13, 238],⟨areaIndex (4,7,8),true,(53507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[236, 24, 30, 275, 269, 27, 246],⟨areaIndex (4,5,7),true,(40401/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[237, 23, 271, 39, 270, 28, 247],⟨areaIndex (4,5,8),true,(123567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[236, 26, 262, 27, 281, 23, 22],⟨areaIndex (0,5,7),true,(98481/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(98481/1000000)⟩, ⟨areaIndex (4,5,8),true,(123567/1000000)⟩, ⟨areaIndex (4,5,7),true,(40401/200000)⟩,
   ⟨areaIndex (4,7,8),true,(53507/500000)⟩, ⟨areaIndex (2,3,4),false,(614257/1000000)⟩, ⟨areaIndex (2,4,5),false,(160871/250000)⟩,
   ⟨areaIndex (1,2,5),true,(351697/1000000)⟩, ⟨areaIndex (3,5,9),true,(73551/200000)⟩, ⟨areaIndex (3,5,7),true,(338903/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(3631/12500)⟩, ⟨areaIndex (2,3,4),true,(89129/250000)⟩, ⟨areaIndex (1,3,4),true,(14429/40000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[207, 8, 254, 27, 285, 34, 282],⟨areaIndex (0,1,7),true,(62027/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[208, 246, 41, 26, 286, 35, 283],⟨areaIndex (0,1,8),true,(5317/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 256, 257, 241, 277, 25],⟨areaIndex (0,3,7),false,(596499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 257, 258, 15, 9],⟨areaIndex (1,2,7),true,(106909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 258, 259, 14, 39],⟨areaIndex (2,3,7),true,(152833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 259, 260, 212, 254],⟨areaIndex (3,5,7),false,(63139/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 260, 261, 263, 252, 13],⟨areaIndex (3,7,9),true,(15959/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[33, 249, 250, 254, 43, 21, 283],⟨areaIndex (0,2,8),true,(175203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[34, 250, 251, 255, 43, 38, 17],⟨areaIndex (2,5,8),true,(360119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[35, 251, 252, 256, 4, 264, 260],⟨areaIndex (2,7,8),true,(50619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 32, 254, 255, 267, 19, 261],⟨areaIndex (2,8,9),true,(122087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[239, 26, 254, 256, 44, 11, 279],⟨areaIndex (0,7,8),true,(146971/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(146971/1000000)⟩, ⟨areaIndex (2,8,9),true,(122087/1000000)⟩, ⟨areaIndex (2,7,8),true,(50619/500000)⟩,
   ⟨areaIndex (2,5,8),true,(360119/1000000)⟩, ⟨areaIndex (0,2,8),true,(175203/500000)⟩, ⟨areaIndex (3,7,9),true,(15959/100000)⟩,
   ⟨areaIndex (3,5,7),false,(63139/100000)⟩, ⟨areaIndex (2,3,7),true,(152833/1000000)⟩, ⟨areaIndex (1,2,7),true,(106909/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(596499/1000000)⟩, ⟨areaIndex (0,1,8),true,(5317/25000)⟩, ⟨areaIndex (0,1,7),true,(62027/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[2, 256],⟨areaIndex (0,2,3),true,(21909/31250)⟩⟩, .regular ⟨.polynomial 23,[3, 257],⟨areaIndex (2,3,5),true,(21909/31250)⟩⟩,
   .regular ⟨.polynomial 24,[12, 287, 276],⟨areaIndex (0,1,3),true,(9967/25000)⟩⟩, .regular ⟨.polynomial 25,[288, 3, 259],⟨areaIndex (0,3,7),true,(332971/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 279, 11],⟨areaIndex (1,2,3),true,(176371/500000)⟩⟩, .regular ⟨.polynomial 41,[13, 37, 272],⟨areaIndex (1,2,4),true,(194471/500000)⟩⟩,
   .regular ⟨.polynomial 28,[273, 272, 20],⟨areaIndex (2,4,5),true,(77601/200000)⟩⟩, .regular ⟨.polynomial 29,[266, 263, 22],⟨areaIndex (3,4,7),true,(146507/500000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 274, 26, 275, 25],⟨areaIndex (1,2,7),true,(107041/1000000)⟩⟩, .regular ⟨.polynomial 0,[31, 275, 7, 276, 26],⟨areaIndex (2,3,7),true,(3057/20000)⟩⟩,
   .regular ⟨.polynomial 43,[260, 26, 297, 279, 9],⟨areaIndex (3,4,9),false,(134109/200000)⟩⟩, .regular ⟨.polynomial 30,[10, 267, 296, 1, 20],⟨areaIndex (2,3,8),true,(133137/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(133137/1000000)⟩, ⟨areaIndex (3,4,9),false,(134109/200000)⟩, ⟨areaIndex (2,3,7),true,(3057/20000)⟩,
   ⟨areaIndex (1,2,7),true,(107041/1000000)⟩, ⟨areaIndex (3,4,7),true,(146507/500000)⟩, ⟨areaIndex (2,4,5),true,(77601/200000)⟩,
   ⟨areaIndex (1,2,4),true,(194471/500000)⟩, ⟨areaIndex (1,2,3),true,(176371/500000)⟩, ⟨areaIndex (0,3,7),true,(332971/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(9967/25000)⟩, ⟨areaIndex (2,3,5),true,(21909/31250)⟩, ⟨areaIndex (0,2,3),true,(21909/31250)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 31,[306, 10, 47, 30, 259],⟨areaIndex (0,2,5),true,(53681/500000)⟩⟩, .regular ⟨.polynomial 32,[0, 274, 297, 11, 30],⟨areaIndex (0,3,5),true,(116841/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[280, 288, 16, 290, 17, 289, 263],⟨areaIndex (5,7,8),true,(30649/200000)⟩⟩, .regular ⟨.polynomial 7,[302, 281, 7, 2, 11, 8, 234],⟨areaIndex (0,4,7),true,(191201/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[39, 282, 8, 34, 291, 9, 235],⟨areaIndex (1,4,7),true,(19039/100000)⟩⟩, .regular ⟨.polynomial 36,[16, 30, 3, 47, 4, 276, 236],⟨areaIndex (0,4,8),true,(123329/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 272, 287, 0, 306, 277, 268],⟨areaIndex (2,4,8),true,(130537/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 32, 295, 0, 37, 278, 238],⟨areaIndex (1,4,8),true,(175403/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 300, 6, 283, 7, 25, 271],⟨areaIndex (5,7,9),true,(26161/250000)⟩⟩, .regular ⟨.polynomial 9,[282, 22, 14, 276, 19, 275, 37],⟨areaIndex (5,8,9),true,(1467/8000)⟩⟩,
   .regular ⟨.polynomial 11,[312, 6, 289],⟨areaIndex (0,2,4),true,(377201/1000000)⟩⟩, .regular ⟨.polynomial 12,[14, 298, 13],⟨areaIndex (1,2,3),true,(352891/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(352891/1000000)⟩, ⟨areaIndex (0,2,4),true,(377201/1000000)⟩, ⟨areaIndex (5,8,9),true,(1467/8000)⟩,
   ⟨areaIndex (5,7,9),true,(26161/250000)⟩, ⟨areaIndex (1,4,8),true,(175403/1000000)⟩, ⟨areaIndex (2,4,8),true,(130537/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(123329/1000000)⟩, ⟨areaIndex (1,4,7),true,(19039/100000)⟩, ⟨areaIndex (0,4,7),true,(191201/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(30649/200000)⟩, ⟨areaIndex (0,3,5),true,(116841/1000000)⟩, ⟨areaIndex (0,2,5),true,(53681/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 39,[15, 7, 291],⟨areaIndex (1,2,4),true,(390431/1000000)⟩⟩, .regular ⟨.polynomial 40,[299, 5, 284],⟨areaIndex (1,3,4),true,(361403/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 7, 285],⟨areaIndex (2,3,4),true,(178337/500000)⟩⟩, .regular ⟨.polynomial 16,[293, 290, 6],⟨areaIndex (2,5,9),true,(72661/250000)⟩⟩,
   .regular ⟨.polynomial 17,[285, 284, 13],⟨areaIndex (3,5,7),true,(67849/200000)⟩⟩, .regular ⟨.polynomial 18,[286, 284, 7],⟨areaIndex (3,5,9),true,(591/1600)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(352891/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(321663/500000)⟩⟩,
   .regular ⟨.polynomial 21,[25],⟨areaIndex (2,3,4),false,(122399/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[285, 305, 313, 44, 15, 13, 287],⟨areaIndex (4,7,8),true,(21431/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[285, 24, 30, 324, 318, 27, 295],⟨areaIndex (4,5,7),true,(25411/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[286, 23, 320, 39, 319, 28, 296],⟨areaIndex (4,5,8),true,(30951/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(30951/250000)⟩, ⟨areaIndex (4,5,7),true,(25411/125000)⟩, ⟨areaIndex (4,7,8),true,(21431/200000)⟩,
   ⟨areaIndex (2,3,4),false,(122399/200000)⟩, ⟨areaIndex (2,4,5),false,(321663/500000)⟩, ⟨areaIndex (1,2,5),true,(352891/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(591/1600)⟩, ⟨areaIndex (3,5,7),true,(67849/200000)⟩, ⟨areaIndex (2,5,9),true,(72661/250000)⟩,
   ⟨areaIndex (2,3,4),true,(178337/500000)⟩, ⟨areaIndex (1,3,4),true,(361403/1000000)⟩, ⟨areaIndex (1,2,4),true,(390431/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[285, 26, 311, 27, 330, 23, 22],⟨areaIndex (0,5,7),true,(98601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[256, 8, 303, 27, 334, 34, 331],⟨areaIndex (0,1,7),true,(124343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[257, 295, 41, 26, 335, 35, 332],⟨areaIndex (0,1,8),true,(6699/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 305, 306, 290, 326, 25],⟨areaIndex (0,3,7),false,(119281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 306, 307, 15, 9],⟨areaIndex (1,2,7),true,(21491/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 307, 308, 14, 39],⟨areaIndex (2,3,7),true,(152911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 308, 309, 261, 303],⟨areaIndex (3,5,7),false,(315661/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 309, 310, 312, 301, 13],⟨areaIndex (3,7,9),true,(159841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[33, 298, 299, 303, 43, 21, 332],⟨areaIndex (0,2,8),true,(8779/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[34, 299, 300, 304, 43, 38, 17],⟨areaIndex (2,5,8),true,(361073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[35, 300, 301, 305, 4, 313, 309],⟨areaIndex (2,7,8),true,(101309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 32, 303, 304, 316, 19, 310],⟨areaIndex (2,8,9),true,(61057/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(61057/500000)⟩, ⟨areaIndex (2,7,8),true,(101309/1000000)⟩, ⟨areaIndex (2,5,8),true,(361073/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(8779/25000)⟩, ⟨areaIndex (3,7,9),true,(159841/1000000)⟩, ⟨areaIndex (3,5,7),false,(315661/500000)⟩,
   ⟨areaIndex (2,3,7),true,(152911/1000000)⟩, ⟨areaIndex (1,2,7),true,(21491/200000)⟩, ⟨areaIndex (0,3,7),false,(119281/200000)⟩,
   ⟨areaIndex (0,1,8),true,(6699/31250)⟩, ⟨areaIndex (0,1,7),true,(124343/1000000)⟩, ⟨areaIndex (0,5,7),true,(98601/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[288, 26, 303, 305, 44, 11, 328],⟨areaIndex (0,7,8),true,(147761/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 305],⟨areaIndex (0,2,3),true,(701159/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 306],⟨areaIndex (2,3,5),true,(701159/1000000)⟩⟩, .regular ⟨.polynomial 24,[12, 336, 325],⟨areaIndex (0,1,3),true,(25023/62500)⟩⟩,
   .regular ⟨.polynomial 25,[337, 3, 308],⟨areaIndex (0,3,7),true,(333761/1000000)⟩⟩, .regular ⟨.polynomial 26,[12, 328, 11],⟨areaIndex (1,2,3),true,(176683/500000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 37, 321],⟨areaIndex (1,2,4),true,(78169/200000)⟩⟩, .regular ⟨.polynomial 28,[322, 321, 20],⟨areaIndex (2,4,5),true,(48661/125000)⟩⟩,
   .regular ⟨.polynomial 29,[315, 312, 22],⟨areaIndex (3,4,7),true,(58631/200000)⟩⟩, .regular ⟨.polynomial 42,[2, 323, 26, 324, 25],⟨areaIndex (1,2,7),true,(21503/200000)⟩⟩,
   .regular ⟨.polynomial 0,[31, 324, 7, 325, 26],⟨areaIndex (2,3,7),true,(152921/1000000)⟩⟩, .regular ⟨.polynomial 43,[309, 26, 346, 328, 9],⟨areaIndex (3,4,9),false,(667941/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(667941/1000000)⟩, ⟨areaIndex (2,3,7),true,(152921/1000000)⟩, ⟨areaIndex (1,2,7),true,(21503/200000)⟩,
   ⟨areaIndex (3,4,7),true,(58631/200000)⟩, ⟨areaIndex (2,4,5),true,(48661/125000)⟩, ⟨areaIndex (1,2,4),true,(78169/200000)⟩,
   ⟨areaIndex (1,2,3),true,(176683/500000)⟩, ⟨areaIndex (0,3,7),true,(333761/1000000)⟩, ⟨areaIndex (0,1,3),true,(25023/62500)⟩,
   ⟨areaIndex (2,3,5),true,(701159/1000000)⟩, ⟨areaIndex (0,2,3),true,(701159/1000000)⟩, ⟨areaIndex (0,7,8),true,(147761/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 30,[10, 316, 345, 1, 20],⟨areaIndex (2,3,8),true,(6659/50000)⟩⟩, .regular ⟨.polynomial 31,[355, 10, 47, 30, 308],⟨areaIndex (0,2,5),true,(53781/500000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 323, 346, 11, 30],⟨areaIndex (0,3,5),true,(116909/1000000)⟩⟩, .regular ⟨.polynomial 5,[329, 337, 16, 339, 17, 338, 312],⟨areaIndex (5,7,8),true,(76719/500000)⟩⟩,
   .regular ⟨.polynomial 7,[351, 330, 7, 2, 11, 8, 283],⟨areaIndex (0,4,7),true,(48023/250000)⟩⟩, .regular ⟨.polynomial 35,[39, 331, 8, 34, 340, 9, 284],⟨areaIndex (1,4,7),true,(23879/125000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 30, 3, 47, 4, 325, 285],⟨areaIndex (0,4,8),true,(123561/1000000)⟩⟩, .regular ⟨.polynomial 8,[17, 321, 336, 0, 355, 326, 317],⟨areaIndex (2,4,8),true,(130573/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 32, 344, 0, 37, 327, 287],⟨areaIndex (1,4,8),true,(10983/62500)⟩⟩, .regular ⟨.polynomial 44,[18, 349, 6, 332, 7, 25, 320],⟨areaIndex (5,7,9),true,(4189/40000)⟩⟩,
   .regular ⟨.polynomial 9,[331, 22, 14, 325, 19, 324, 37],⟨areaIndex (5,8,9),true,(184263/1000000)⟩⟩, .regular ⟨.polynomial 11,[361, 6, 338],⟨areaIndex (0,2,4),true,(94523/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(94523/250000)⟩, ⟨areaIndex (5,8,9),true,(184263/1000000)⟩, ⟨areaIndex (5,7,9),true,(4189/40000)⟩,
   ⟨areaIndex (1,4,8),true,(10983/62500)⟩, ⟨areaIndex (2,4,8),true,(130573/1000000)⟩, ⟨areaIndex (0,4,8),true,(123561/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(23879/125000)⟩, ⟨areaIndex (0,4,7),true,(48023/250000)⟩, ⟨areaIndex (5,7,8),true,(76719/500000)⟩,
   ⟨areaIndex (0,3,5),true,(116909/1000000)⟩, ⟨areaIndex (0,2,5),true,(53781/500000)⟩, ⟨areaIndex (2,3,8),true,(6659/50000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 12,[14, 347, 13],⟨areaIndex (1,2,3),true,(88359/250000)⟩⟩, .regular ⟨.polynomial 39,[15, 7, 340],⟨areaIndex (1,2,4),true,(391547/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[348, 5, 333],⟨areaIndex (1,3,4),true,(5652/15625)⟩⟩, .regular ⟨.polynomial 13,[14, 7, 334],⟨areaIndex (2,3,4),true,(356753/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[342, 339, 6],⟨areaIndex (2,5,9),true,(11629/40000)⟩⟩, .regular ⟨.polynomial 17,[334, 333, 13],⟨areaIndex (3,5,7),true,(169719/500000)⟩⟩,
   .regular ⟨.polynomial 18,[335, 333, 7],⟨areaIndex (3,5,9),true,(370263/1000000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(88359/250000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(643247/1000000)⟩⟩, .regular ⟨.polynomial 21,[25],⟨areaIndex (2,3,4),false,(76339/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[334, 354, 362, 44, 15, 13, 336],⟨areaIndex (4,7,8),true,(4289/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[334, 24, 30, 373, 367, 27, 344],⟨areaIndex (4,5,7),true,(204031/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(204031/1000000)⟩, ⟨areaIndex (4,7,8),true,(4289/40000)⟩, ⟨areaIndex (2,3,4),false,(76339/125000)⟩,
   ⟨areaIndex (2,4,5),false,(643247/1000000)⟩, ⟨areaIndex (1,2,5),true,(88359/250000)⟩, ⟨areaIndex (3,5,9),true,(370263/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(169719/500000)⟩, ⟨areaIndex (2,5,9),true,(11629/40000)⟩, ⟨areaIndex (2,3,4),true,(356753/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(5652/15625)⟩, ⟨areaIndex (1,2,4),true,(391547/1000000)⟩, ⟨areaIndex (1,2,3),true,(88359/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[335, 23, 369, 39, 368, 28, 345],⟨areaIndex (4,5,8),true,(123937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[334, 26, 360, 27, 379, 23, 22],⟨areaIndex (0,5,7),true,(19731/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[305, 8, 352, 27, 383, 34, 380],⟨areaIndex (0,1,7),true,(31129/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[306, 344, 41, 26, 384, 35, 381],⟨areaIndex (0,1,8),true,(215361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 354, 355, 339, 375, 25],⟨areaIndex (0,3,7),false,(596359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 355, 356, 15, 9],⟨areaIndex (1,2,7),true,(26927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 356, 357, 14, 39],⟨areaIndex (2,3,7),true,(152951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 357, 358, 310, 352],⟨areaIndex (3,5,7),false,(78911/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 8, 358, 359, 361, 350, 13],⟨areaIndex (3,7,9),true,(79989/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[33, 347, 348, 352, 43, 21, 381],⟨areaIndex (0,2,8),true,(14063/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[34, 348, 349, 353, 43, 38, 17],⟨areaIndex (2,5,8),true,(180797/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[35, 349, 350, 354, 4, 362, 358],⟨areaIndex (2,7,8),true,(101347/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(101347/1000000)⟩, ⟨areaIndex (2,5,8),true,(180797/500000)⟩, ⟨areaIndex (0,2,8),true,(14063/40000)⟩,
   ⟨areaIndex (3,7,9),true,(79989/500000)⟩, ⟨areaIndex (3,5,7),false,(78911/125000)⟩, ⟨areaIndex (2,3,7),true,(152951/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(26927/250000)⟩, ⟨areaIndex (0,3,7),false,(596359/1000000)⟩, ⟨areaIndex (0,1,8),true,(215361/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(31129/250000)⟩, ⟨areaIndex (0,5,7),true,(19731/200000)⟩, ⟨areaIndex (4,5,8),true,(123937/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 32, 352, 353, 365, 19, 359],⟨areaIndex (2,8,9),true,(7633/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[337, 26, 352, 354, 44, 11, 377],⟨areaIndex (0,7,8),true,(9263/62500)⟩⟩,
   .regular ⟨.polynomial 22,[2, 354],⟨areaIndex (0,2,3),true,(701197/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 355],⟨areaIndex (2,3,5),true,(701197/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 385, 374],⟨areaIndex (0,1,3),true,(401361/1000000)⟩⟩, .regular ⟨.polynomial 25,[386, 3, 357],⟨areaIndex (0,3,7),true,(5222/15625)⟩⟩,
   .regular ⟨.polynomial 26,[12, 377, 11],⟨areaIndex (1,2,3),true,(353659/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 37, 370],⟨areaIndex (1,2,4),true,(19587/50000)⟩⟩,
   .regular ⟨.polynomial 28,[371, 370, 20],⟨areaIndex (2,4,5),true,(390031/1000000)⟩⟩, .regular ⟨.polynomial 29,[364, 361, 22],⟨areaIndex (3,4,7),true,(11729/40000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 372, 26, 373, 25],⟨areaIndex (1,2,7),true,(13467/125000)⟩⟩, .regular ⟨.polynomial 0,[31, 373, 7, 374, 26],⟨areaIndex (2,3,7),true,(152957/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(152957/1000000)⟩, ⟨areaIndex (1,2,7),true,(13467/125000)⟩, ⟨areaIndex (3,4,7),true,(11729/40000)⟩,
   ⟨areaIndex (2,4,5),true,(390031/1000000)⟩, ⟨areaIndex (1,2,4),true,(19587/50000)⟩, ⟨areaIndex (1,2,3),true,(353659/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(5222/15625)⟩, ⟨areaIndex (0,1,3),true,(401361/1000000)⟩, ⟨areaIndex (2,3,5),true,(701197/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(701197/1000000)⟩, ⟨areaIndex (0,7,8),true,(9263/62500)⟩, ⟨areaIndex (2,8,9),true,(7633/62500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 43,[358, 26, 395, 377, 9],⟨areaIndex (3,4,9),false,(666467/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 365, 394, 1, 20],⟨areaIndex (2,3,8),true,(66601/500000)⟩⟩,
   .regular ⟨.polynomial 31,[404, 10, 47, 30, 357],⟨areaIndex (0,2,5),true,(53827/500000)⟩⟩, .regular ⟨.polynomial 32,[0, 372, 395, 11, 30],⟨areaIndex (0,3,5),true,(58471/500000)⟩⟩,
   .regular ⟨.polynomial 5,[378, 386, 16, 388, 17, 387, 361],⟨areaIndex (5,7,8),true,(153543/1000000)⟩⟩, .regular ⟨.polynomial 7,[400, 379, 7, 2, 11, 8, 332],⟨areaIndex (0,4,7),true,(48149/250000)⟩⟩,
   .regular ⟨.polynomial 35,[39, 380, 8, 34, 389, 9, 333],⟨areaIndex (1,4,7),true,(11959/62500)⟩⟩, .regular ⟨.polynomial 36,[16, 30, 3, 47, 4, 374, 334],⟨areaIndex (0,4,8),true,(15461/125000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 370, 385, 0, 404, 375, 366],⟨areaIndex (2,4,8),true,(130593/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 32, 393, 0, 37, 376, 336],⟨areaIndex (1,4,8),true,(17589/100000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 398, 6, 381, 7, 25, 369],⟨areaIndex (5,7,9),true,(20953/200000)⟩⟩, .regular ⟨.polynomial 9,[380, 22, 14, 374, 19, 373, 37],⟨areaIndex (5,8,9),true,(184771/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(184771/1000000)⟩, ⟨areaIndex (5,7,9),true,(20953/200000)⟩, ⟨areaIndex (1,4,8),true,(17589/100000)⟩,
   ⟨areaIndex (2,4,8),true,(130593/1000000)⟩, ⟨areaIndex (0,4,8),true,(15461/125000)⟩, ⟨areaIndex (1,4,7),true,(11959/62500)⟩,
   ⟨areaIndex (0,4,7),true,(48149/250000)⟩, ⟨areaIndex (5,7,8),true,(153543/1000000)⟩, ⟨areaIndex (0,3,5),true,(58471/500000)⟩,
   ⟨areaIndex (0,2,5),true,(53827/500000)⟩, ⟨areaIndex (2,3,8),true,(66601/500000)⟩, ⟨areaIndex (3,4,9),false,(666467/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 11,[410, 6, 387],⟨areaIndex (0,2,4),true,(94649/250000)⟩⟩, .regular ⟨.polynomial 12,[14, 396, 13],⟨areaIndex (1,2,3),true,(353693/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 7, 389],⟨areaIndex (1,2,4),true,(4901/12500)⟩⟩, .regular ⟨.polynomial 40,[397, 5, 382],⟨areaIndex (1,3,4),true,(36189/100000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 7, 383],⟨areaIndex (2,3,4),true,(71359/200000)⟩⟩, .regular ⟨.polynomial 16,[391, 388, 6],⟨areaIndex (2,5,9),true,(58153/200000)⟩⟩,
   .regular ⟨.polynomial 17,[383, 382, 13],⟨areaIndex (3,5,7),true,(339543/1000000)⟩⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (1,2,5),true,(353693/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,5),false,(128641/200000)⟩⟩, .regular ⟨.polynomial 21,[24],⟨areaIndex (2,3,4),false,(609969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[382, 402, 410, 43, 14, 12, 384],⟨areaIndex (4,7,8),true,(107261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[382, 23, 29, 421, 415, 26, 392],⟨areaIndex (4,5,7),true,(102229/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(102229/500000)⟩, ⟨areaIndex (4,7,8),true,(107261/1000000)⟩, ⟨areaIndex (2,3,4),false,(609969/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(128641/200000)⟩, ⟨areaIndex (1,2,5),true,(353693/1000000)⟩, ⟨areaIndex (3,5,7),true,(339543/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(58153/200000)⟩, ⟨areaIndex (2,3,4),true,(71359/200000)⟩, ⟨areaIndex (1,3,4),true,(36189/100000)⟩,
   ⟨areaIndex (1,2,4),true,(4901/12500)⟩, ⟨areaIndex (1,2,3),true,(353693/1000000)⟩, ⟨areaIndex (0,2,4),true,(94649/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[383, 22, 417, 38, 416, 27, 393],⟨areaIndex (4,5,8),true,(24803/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[382, 25, 408, 26, 427, 22, 21],⟨areaIndex (0,5,7),true,(2467/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[353, 7, 400, 26, 431, 33, 428],⟨areaIndex (0,1,7),true,(62309/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[354, 392, 40, 25, 432, 34, 429],⟨areaIndex (0,1,8),true,(107967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 402, 403, 387, 423, 24],⟨areaIndex (0,3,7),false,(119267/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 5, 403, 404, 14, 9],⟨areaIndex (1,2,7),true,(10783/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 6, 404, 405, 13, 38],⟨areaIndex (2,3,7),true,(152973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 7, 405, 406, 358, 400],⟨areaIndex (3,5,7),false,(63127/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[31, 394, 395, 399, 41, 19, 428],⟨areaIndex (0,2,8),true,(351811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[32, 395, 396, 400, 41, 36, 15],⟨areaIndex (2,5,8),true,(361889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[33, 396, 397, 401, 3, 409, 405],⟨areaIndex (2,7,8),true,(12671/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 30, 399, 400, 412, 17, 406],⟨areaIndex (2,8,9),true,(24427/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(24427/200000)⟩, ⟨areaIndex (2,7,8),true,(12671/125000)⟩, ⟨areaIndex (2,5,8),true,(361889/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(351811/1000000)⟩, ⟨areaIndex (3,5,7),false,(63127/100000)⟩, ⟨areaIndex (2,3,7),true,(152973/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(10783/100000)⟩, ⟨areaIndex (0,3,7),false,(119267/200000)⟩, ⟨areaIndex (0,1,8),true,(107967/500000)⟩,
   ⟨areaIndex (0,1,7),true,(62309/500000)⟩, ⟨areaIndex (0,5,7),true,(2467/25000)⟩, ⟨areaIndex (4,5,8),true,(24803/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[384, 24, 399, 401, 42, 10, 424],⟨areaIndex (0,7,8),true,(148463/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 401],⟨areaIndex (0,2,3),true,(350609/500000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 402],⟨areaIndex (2,3,5),true,(350609/500000)⟩⟩, .regular ⟨.polynomial 24,[11, 432, 421],⟨areaIndex (0,1,3),true,(200967/500000)⟩⟩,
   .regular ⟨.polynomial 25,[433, 3, 404],⟨areaIndex (0,3,7),true,(334463/1000000)⟩⟩, .regular ⟨.polynomial 26,[11, 424, 10],⟨areaIndex (1,2,3),true,(353803/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 35, 417],⟨areaIndex (1,2,4),true,(196087/500000)⟩⟩, .regular ⟨.polynomial 28,[418, 417, 19],⟨areaIndex (2,4,5),true,(195229/500000)⟩⟩,
   .regular ⟨.polynomial 29,[411, 408, 21],⟨areaIndex (3,4,7),true,(293261/1000000)⟩⟩, .regular ⟨.polynomial 42,[2, 419, 25, 420, 24],⟨areaIndex (1,2,7),true,(107843/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[29, 420, 7, 421, 25],⟨areaIndex (2,3,7),true,(9561/62500)⟩⟩, .regular ⟨.polynomial 43,[405, 25, 442, 424, 9],⟨areaIndex (3,4,9),false,(332807/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(332807/500000)⟩, ⟨areaIndex (2,3,7),true,(9561/62500)⟩, ⟨areaIndex (1,2,7),true,(107843/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(293261/1000000)⟩, ⟨areaIndex (2,4,5),true,(195229/500000)⟩, ⟨areaIndex (1,2,4),true,(196087/500000)⟩,
   ⟨areaIndex (1,2,3),true,(353803/1000000)⟩, ⟨areaIndex (0,3,7),true,(334463/1000000)⟩, ⟨areaIndex (0,1,3),true,(200967/500000)⟩,
   ⟨areaIndex (2,3,5),true,(350609/500000)⟩, ⟨areaIndex (0,2,3),true,(350609/500000)⟩, ⟨areaIndex (0,7,8),true,(148463/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 30,[10, 412, 441, 1, 19],⟨areaIndex (2,3,8),true,(133213/1000000)⟩⟩, .regular ⟨.polynomial 31,[451, 10, 45, 29, 404],⟨areaIndex (0,2,5),true,(107699/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 419, 442, 11, 29],⟨areaIndex (0,3,5),true,(731/6250)⟩⟩, .regular ⟨.polynomial 5,[425, 433, 16, 435, 17, 434, 408],⟨areaIndex (5,7,8),true,(153601/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[36, 426, 7, 32, 435, 8, 379],⟨areaIndex (1,4,7),true,(95751/500000)⟩⟩, .regular ⟨.polynomial 36,[15, 28, 2, 44, 3, 420, 380],⟨areaIndex (0,4,8),true,(123761/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[16, 416, 431, 0, 450, 421, 412],⟨areaIndex (2,4,8),true,(32651/250000)⟩⟩, .regular ⟨.polynomial 37,[13, 30, 439, 0, 35, 422, 382],⟨areaIndex (1,4,8),true,(87987/500000)⟩⟩,
   .regular ⟨.polynomial 9,[425, 20, 12, 419, 17, 418, 34],⟨areaIndex (5,8,9),true,(37013/200000)⟩⟩, .regular ⟨.polynomial 12,[11, 440, 10],⟨areaIndex (1,2,3),true,(353819/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 5, 433],⟨areaIndex (1,2,4),true,(78469/200000)⟩⟩, .regular ⟨.polynomial 40,[441, 3, 426],⟨areaIndex (1,3,4),true,(180987/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(180987/500000)⟩, ⟨areaIndex (1,2,4),true,(78469/200000)⟩, ⟨areaIndex (1,2,3),true,(353819/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(37013/200000)⟩, ⟨areaIndex (1,4,8),true,(87987/500000)⟩, ⟨areaIndex (2,4,8),true,(32651/250000)⟩,
   ⟨areaIndex (0,4,8),true,(123761/1000000)⟩, ⟨areaIndex (1,4,7),true,(95751/500000)⟩, ⟨areaIndex (5,7,8),true,(153601/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(731/6250)⟩, ⟨areaIndex (0,2,5),true,(107699/1000000)⟩, ⟨areaIndex (2,3,8),true,(133213/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 13,[11, 5, 427],⟨areaIndex (2,3,4),true,(356817/1000000)⟩⟩, .regular ⟨.polynomial 17,[426, 425, 9],⟨areaIndex (3,5,7),true,(339601/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[427, 425, 5],⟨areaIndex (3,5,9),true,(74213/200000)⟩⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (1,2,5),true,(353819/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (2,4,5),false,(643183/1000000)⟩⟩, .regular ⟨.polynomial 21,[21],⟨areaIndex (2,3,4),false,(304771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[426, 446, 454, 39, 12, 10, 428],⟨areaIndex (4,7,8),true,(107281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[426, 20, 26, 465, 459, 23, 436],⟨areaIndex (4,5,7),true,(204703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[427, 19, 461, 35, 460, 24, 437],⟨areaIndex (4,5,8),true,(6203/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[426, 22, 452, 23, 471, 19, 18],⟨areaIndex (0,5,7),true,(24673/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[397, 8, 444, 23, 475, 30, 472],⟨areaIndex (0,1,7),true,(31169/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[6, 3, 445, 446, 430, 466, 20],⟨areaIndex (0,3,7),false,(596323/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(596323/1000000)⟩, ⟨areaIndex (0,1,7),true,(31169/250000)⟩, ⟨areaIndex (0,5,7),true,(24673/250000)⟩,
   ⟨areaIndex (4,5,8),true,(6203/50000)⟩, ⟨areaIndex (4,5,7),true,(204703/1000000)⟩, ⟨areaIndex (4,7,8),true,(107281/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(304771/500000)⟩, ⟨areaIndex (2,4,5),false,(643183/1000000)⟩, ⟨areaIndex (1,2,5),true,(353819/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(74213/200000)⟩, ⟨areaIndex (3,5,7),true,(339601/1000000)⟩, ⟨areaIndex (2,3,4),true,(356817/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[7, 4, 446, 447, 13, 8],⟨areaIndex (1,2,7),true,(10789/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 5, 447, 448, 12, 34],⟨areaIndex (2,3,7),true,(19123/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 6, 448, 449, 451, 440, 11],⟨areaIndex (3,7,9),true,(1601/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[27, 437, 438, 442, 1, 450, 446],⟨areaIndex (2,7,8),true,(101381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[424, 19, 439, 441, 35, 6, 464],⟨areaIndex (0,7,8),true,(148609/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 441],⟨areaIndex (0,2,3),true,(701231/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 442],⟨areaIndex (2,3,5),true,(701231/1000000)⟩⟩, .regular ⟨.polynomial 45,[8, 467, 459],⟨areaIndex (0,1,9),true,(77669/250000)⟩⟩,
   .regular ⟨.polynomial 25,[473, 3, 444],⟨areaIndex (0,3,7),true,(334609/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 28, 456],⟨areaIndex (1,2,4),true,(49049/125000)⟩⟩,
   .regular ⟨.polynomial 46,[465, 462, 7],⟨areaIndex (1,3,9),true,(3461/10000)⟩⟩, .regular ⟨.polynomial 28,[458, 457, 15],⟨areaIndex (2,4,5),true,(390703/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(390703/1000000)⟩, ⟨areaIndex (1,3,9),true,(3461/10000)⟩, ⟨areaIndex (1,2,4),true,(49049/125000)⟩,
   ⟨areaIndex (0,3,7),true,(334609/1000000)⟩, ⟨areaIndex (0,1,9),true,(77669/250000)⟩, ⟨areaIndex (2,3,5),true,(701231/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(701231/1000000)⟩, ⟨areaIndex (0,7,8),true,(148609/1000000)⟩, ⟨areaIndex (2,7,8),true,(101381/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(1601/10000)⟩, ⟨areaIndex (2,3,7),true,(19123/125000)⟩, ⟨areaIndex (1,2,7),true,(10789/100000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 29,[451, 448, 17],⟨areaIndex (3,4,7),true,(293281/1000000)⟩⟩, .regular ⟨.polynomial 42,[3, 459, 21, 460, 20],⟨areaIndex (1,2,7),true,(107897/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[25, 460, 7, 461, 21],⟨areaIndex (2,3,7),true,(76493/500000)⟩⟩, .regular ⟨.polynomial 43,[445, 21, 482, 464, 9],⟨areaIndex (3,4,9),false,(665123/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 452, 481, 1, 16],⟨areaIndex (2,3,8),true,(6661/50000)⟩⟩, .regular ⟨.polynomial 31,[491, 10, 38, 25, 444],⟨areaIndex (0,2,5),true,(107721/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 459, 482, 11, 25],⟨areaIndex (0,3,5),true,(116969/1000000)⟩⟩, .regular ⟨.polynomial 35,[31, 465, 6, 27, 474, 7, 418],⟨areaIndex (1,4,7),true,(5987/31250)⟩⟩,
   .regular ⟨.polynomial 36,[14, 23, 1, 37, 2, 459, 419],⟨areaIndex (0,4,8),true,(123803/1000000)⟩⟩, .regular ⟨.polynomial 8,[15, 455, 470, 0, 489, 460, 451],⟨areaIndex (2,4,8),true,(13061/100000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 477, 7],⟨areaIndex (1,2,3),true,(353883/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 3, 470],⟨areaIndex (1,2,4),true,(392481/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(392481/1000000)⟩, ⟨areaIndex (1,2,3),true,(353883/1000000)⟩, ⟨areaIndex (2,4,8),true,(13061/100000)⟩,
   ⟨areaIndex (0,4,8),true,(123803/1000000)⟩, ⟨areaIndex (1,4,7),true,(5987/31250)⟩, ⟨areaIndex (0,3,5),true,(116969/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(107721/1000000)⟩, ⟨areaIndex (2,3,8),true,(6661/50000)⟩, ⟨areaIndex (3,4,9),false,(665123/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(76493/500000)⟩, ⟨areaIndex (1,2,7),true,(107897/1000000)⟩, ⟨areaIndex (3,4,7),true,(293281/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 47,[10, 477, 20],⟨areaIndex (1,2,8),true,(151139/500000)⟩⟩, .regular ⟨.polynomial 13,[8, 3, 464],⟨areaIndex (2,3,4),true,(35683/100000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (1,2,5),true,(353883/1000000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(64317/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[459, 13, 19, 498, 492, 16, 469],⟨areaIndex (4,5,7),true,(51211/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[1, 0, 475, 476, 5, 2],⟨areaIndex (1,2,7),true,(107921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[2, 1, 476, 477, 4, 23],⟨areaIndex (2,3,7),true,(152991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[15, 465, 466, 470, 0, 478, 474],⟨areaIndex (2,7,8),true,(25347/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(25347/250000)⟩, ⟨areaIndex (2,3,7),true,(152991/1000000)⟩, ⟨areaIndex (1,2,7),true,(107921/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(51211/250000)⟩, ⟨areaIndex (2,4,5),false,(64317/100000)⟩, ⟨areaIndex (1,2,5),true,(353883/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(35683/100000)⟩, ⟨areaIndex (1,2,8),true,(151139/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(77669/250000)⟩, ⟨areaIndex (0,2,3),true,(701231/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(334609/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(392481/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(76933/100000)⟩, ⟨areaIndex (1,2,7),true,(107921/1000000)⟩, ⟨areaIndex (1,2,8),true,(151139/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(3461/10000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(25347/250000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmmmStage1
