module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((25767/200000),(323757/500000)), ((106753/1000000),(201211/500000)), ((237657/500000),(828351/1000000)), ((606779/1000000),(907/1000)), ((241829/1000000),(765441/1000000)), ((303299/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((243977/500000),(207061/250000)), ((205499/1000000),(619003/1000000)), ((106753/1000000),(22817/40000)), ((272837/1000000),(208973/250000)), ((826883/1000000),(1)), ((365537/1000000),(11334/15625))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(6792713813/7812500000)⟩, ⟨areaIndex (2,5,7),false,(323575395971/500000000000)⟩, ⟨areaIndex (2,4,9),false,(542226887/781250000)⟩,
   ⟨areaIndex (2,3,5),false,(477897899/500000000)⟩, ⟨areaIndex (2,3,4),false,(147291379/200000000)⟩, ⟨areaIndex (1,5,9),false,(15166922877/15625000000)⟩,
   ⟨areaIndex (1,5,7),false,(787571427259/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(765441/1000000)⟩, ⟨areaIndex (1,3,5),false,(990071971/1000000000)⟩,
   ⟨areaIndex (1,2,5),false,(360799/500000)⟩, ⟨areaIndex (1,2,3),false,(327244693/500000000)⟩, ⟨areaIndex (0,3,5),false,(174233/200000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(431229743793/500000000000)⟩, ⟨areaIndex (0,1,4),false,(318740942383/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(187984218773/250000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606617322293/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(268319767/1000000000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(22250529651/62500000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(22482119479/125000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (6792713813/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (323575395971/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (542226887/781250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (477897899/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (147291379/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (15166922877/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (787571427259/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (765441/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990071971/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (360799/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (327244693/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (174233/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (431229743793/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (318740942383/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (187984218773/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606617322293/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (268319767/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (22250529651/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (22482119479/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 8 1 2 3 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 3 0 5 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 8 1 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,1,4) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,4) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,3,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,5,7) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (0,5,9) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (1,2,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,5,7) 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 5 0 3 7 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 5 0 3 8 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,2,3,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,4,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,3,5,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,2,3,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,2,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 5 1 3 4 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 5 1 3 7 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 29, 25],⟨areaIndex (3,5,7),false,(145949/250000)⟩⟩, .regular ⟨.polynomial 1,[58, 38, 55, 41, 16],⟨areaIndex (1,2,5),true,(109533/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[53, 27, 52, 31, 5],⟨areaIndex (0,2,7),true,(112969/1000000)⟩⟩, .regular ⟨.polynomial 3,[32, 26, 31, 28, 6],⟨areaIndex (2,7,9),true,(94673/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 33, 40, 34, 14],⟨areaIndex (3,5,7),true,(184811/1000000)⟩⟩, .regular ⟨.polynomial 5,[42, 23, 41, 24, 4],⟨areaIndex (1,3,9),true,(2229/20000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 26, 34, 28, 10],⟨areaIndex (3,5,9),true,(49691/500000)⟩⟩, .regular ⟨.polynomial 7,[34, 0, 30, 29, 10],⟨areaIndex (4,5,9),true,(12067/125000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 24, 32, 3, 9],⟨areaIndex (3,5,8),true,(126291/1000000)⟩⟩, .regular ⟨.polynomial 9,[37, 1, 32, 29, 11],⟨areaIndex (3,5,9),true,(13241/125000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 54, 40, 62, 8, 58, 18],⟨areaIndex (0,2,8),true,(20337/200000)⟩⟩, .regular ⟨.polynomial 11,[56, 39, 53, 41, 54, 40, 24],⟨areaIndex (5,7,9),true,(33751/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(33751/250000)⟩, ⟨areaIndex (0,2,8),true,(20337/200000)⟩, ⟨areaIndex (3,5,9),true,(13241/125000)⟩,
   ⟨areaIndex (3,5,8),true,(126291/1000000)⟩, ⟨areaIndex (4,5,9),true,(12067/125000)⟩, ⟨areaIndex (3,5,9),true,(49691/500000)⟩,
   ⟨areaIndex (1,3,9),true,(2229/20000)⟩, ⟨areaIndex (3,5,7),true,(184811/1000000)⟩, ⟨areaIndex (2,7,9),true,(94673/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(112969/1000000)⟩, ⟨areaIndex (1,2,5),true,(109533/1000000)⟩, ⟨areaIndex (3,5,7),false,(145949/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[52, 29, 42, 46, 10, 33, 20],⟨areaIndex (2,4,8),true,(20337/200000)⟩⟩, .regular ⟨.polynomial 13,[61, 57, 4],⟨areaIndex (0,3,5),true,(312291/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 38, 31],⟨areaIndex (2,4,5),true,(57537/200000)⟩⟩, .regular ⟨.polynomial 15,[15, 11, 3],⟨areaIndex (2,5,7),false,(639791/1000000)⟩⟩,
   .support 16 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [61, 0] ⟨areaIndex (0,2,5),true,(104511/1000000)⟩, .regular ⟨.polynomial 17,[57],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 18,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 19,[50],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 19,[5],⟨areaIndex (2,3,4),false,(142463/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[35, 55, 67, 73, 72, 61, 52],⟨areaIndex (2,3,8),true,(145117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[36, 56, 68, 74, 69, 16, 42],⟨areaIndex (3,8,9),true,(95691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[35, 19, 65, 20, 72, 54, 43],⟨areaIndex (3,4,7),true,(71649/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(71649/500000)⟩, ⟨areaIndex (3,8,9),true,(95691/1000000)⟩, ⟨areaIndex (2,3,8),true,(145117/500000)⟩,
   ⟨areaIndex (2,3,4),false,(142463/200000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(104511/1000000)⟩, ⟨areaIndex (2,5,7),false,(639791/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(57537/200000)⟩, ⟨areaIndex (0,3,5),true,(312291/1000000)⟩, ⟨areaIndex (2,4,8),true,(20337/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[36, 20, 66, 21, 10, 54, 14],⟨areaIndex (3,5,7),true,(53221/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[37, 21, 67, 22, 73, 3, 2],⟨areaIndex (3,7,8),true,(29967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[37, 17, 70, 74, 79, 62, 59],⟨areaIndex (1,7,8),true,(14107/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[38, 18, 71, 75, 69, 45, 15],⟨areaIndex (7,8,9),true,(24371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[38, 57, 64, 67, 80, 17, 76],⟨areaIndex (0,7,8),true,(47117/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[36, 46, 61, 63, 69, 60, 59],⟨areaIndex (2,3,8),true,(329421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[37, 47, 62, 64, 69, 56, 55],⟨areaIndex (2,7,8),true,(57799/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[37, 47, 4, 63, 25, 21, 49],⟨areaIndex (3,8,9),true,(97031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[11, 8, 58, 61, 89, 88, 87],⟨areaIndex (0,1,7),true,(8039/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 9, 59, 62, 15, 70, 68],⟨areaIndex (1,5,7),true,(321773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[15, 9, 59, 63, 74, 16],⟨areaIndex (1,2,7),true,(114429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[16, 10, 60, 64, 16],⟨areaIndex (2,5,7),false,(150279/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(150279/250000)⟩, ⟨areaIndex (1,2,7),true,(114429/1000000)⟩, ⟨areaIndex (1,5,7),true,(321773/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(8039/62500)⟩, ⟨areaIndex (3,8,9),true,(97031/1000000)⟩, ⟨areaIndex (2,7,8),true,(57799/500000)⟩,
   ⟨areaIndex (2,3,8),true,(329421/1000000)⟩, ⟨areaIndex (0,7,8),true,(47117/500000)⟩, ⟨areaIndex (7,8,9),true,(24371/250000)⟩,
   ⟨areaIndex (1,7,8),true,(14107/125000)⟩, ⟨areaIndex (3,7,8),true,(29967/250000)⟩, ⟨areaIndex (3,5,7),true,(53221/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[17, 11, 61, 65, 17],⟨areaIndex (3,5,7),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[17, 54, 61, 24, 94, 92, 91],⟨areaIndex (0,1,8),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 54, 7, 62, 69, 60, 14],⟨areaIndex (3,4,8),true,(64779/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 55, 8, 63, 69, 14],⟨areaIndex (3,5,8),true,(70153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 56, 9, 64, 63, 28],⟨areaIndex (5,8,9),true,(128257/1000000)⟩⟩, .regular ⟨.polynomial 20,[15, 57],⟨areaIndex (2,3,5),true,(359859/500000)⟩⟩,
   .regular ⟨.polynomial 21,[58, 14],⟨areaIndex (2,5,9),true,(348667/500000)⟩⟩, .regular ⟨.polynomial 22,[5, 89, 77],⟨areaIndex (0,1,4),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[92, 90, 5],⟨areaIndex (0,3,4),true,(157779/500000)⟩⟩, .regular ⟨.polynomial 24,[93, 89, 5],⟨areaIndex (0,3,5),true,(163153/500000)⟩⟩,
   .regular ⟨.polynomial 25,[90, 17, 62],⟨areaIndex (0,5,7),true,(140117/500000)⟩⟩, .regular ⟨.polynomial 26,[91, 88, 6],⟨areaIndex (0,5,9),true,(314257/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(314257/1000000)⟩, ⟨areaIndex (0,5,7),true,(140117/500000)⟩, ⟨areaIndex (0,3,5),true,(163153/500000)⟩,
   ⟨areaIndex (0,3,4),true,(157779/500000)⟩, ⟨areaIndex (0,1,4),true,(302991/1000000)⟩, ⟨areaIndex (2,5,9),true,(348667/500000)⟩,
   ⟨areaIndex (2,3,5),true,(359859/500000)⟩, ⟨areaIndex (5,8,9),true,(128257/1000000)⟩, ⟨areaIndex (3,5,8),true,(70153/500000)⟩,
   ⟨areaIndex (3,4,8),true,(64779/500000)⟩, ⟨areaIndex (0,1,8),true,(116991/1000000)⟩, ⟨areaIndex (3,5,7),false,(107/200)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[13, 84, 77],⟨areaIndex (1,2,3),true,(300429/1000000)⟩⟩, .regular ⟨.polynomial 28,[78, 75, 25],⟨areaIndex (2,3,4),true,(164649/500000)⟩⟩,
   .regular ⟨.polynomial 29,[74, 19, 66],⟨areaIndex (2,5,7),true,(150799/500000)⟩⟩, .regular ⟨.polynomial 2,[102, 0, 34, 80, 32],⟨areaIndex (0,2,7),true,(16137/125000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 1, 34, 81, 33],⟨areaIndex (1,2,7),true,(64253/500000)⟩⟩, .regular ⟨.polynomial 3,[82, 10, 81, 2, 34],⟨areaIndex (2,7,9),true,(51213/500000)⟩⟩,
   .regular ⟨.polynomial 5,[91, 72, 90, 44, 17],⟨areaIndex (1,3,9),true,(123863/1000000)⟩⟩, .regular ⟨.polynomial 6,[13, 75, 83, 77, 34],⟨areaIndex (3,5,9),true,(26527/250000)⟩⟩,
   .regular ⟨.polynomial 31,[110, 14, 10, 38, 64],⟨areaIndex (0,2,5),true,(159557/1000000)⟩⟩, .regular ⟨.polynomial 32,[39, 17, 94, 81, 38],⟨areaIndex (1,5,8),true,(105359/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[43, 2, 15, 80, 39],⟨areaIndex (4,5,9),true,(105157/1000000)⟩⟩, .regular ⟨.polynomial 8,[17, 75, 83, 34, 23],⟨areaIndex (3,5,8),true,(36071/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(36071/250000)⟩, ⟨areaIndex (4,5,9),true,(105157/1000000)⟩, ⟨areaIndex (1,5,8),true,(105359/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(159557/1000000)⟩, ⟨areaIndex (3,5,9),true,(26527/250000)⟩, ⟨areaIndex (1,3,9),true,(123863/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(51213/500000)⟩, ⟨areaIndex (1,2,7),true,(64253/500000)⟩, ⟨areaIndex (0,2,7),true,(16137/125000)⟩,
   ⟨areaIndex (2,5,7),true,(150799/500000)⟩, ⟨areaIndex (2,3,4),true,(164649/500000)⟩, ⟨areaIndex (1,2,3),true,(300429/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 9,[88, 1, 17, 80, 62],⟨areaIndex (3,5,9),true,(10753/100000)⟩⟩, .regular ⟨.polynomial 10,[12, 105, 19, 23, 43, 109, 69],⟨areaIndex (0,2,8),true,(8717/62500)⟩⟩,
   .regular ⟨.polynomial 11,[15, 90, 104, 20, 14, 91, 75],⟨areaIndex (5,7,9),true,(8857/62500)⟩⟩, .regular ⟨.polynomial 33,[81, 6, 105, 21, 110, 12, 63],⟨areaIndex (0,3,7),true,(31577/250000)⟩⟩,
   .regular ⟨.polynomial 34,[112, 21, 32, 7, 111, 88, 45],⟨areaIndex (0,8,9),true,(49053/500000)⟩⟩, .regular ⟨.polynomial 12,[16, 82, 23, 99, 47, 26, 73],⟨areaIndex (2,4,8),true,(66167/500000)⟩⟩,
   .regular ⟨.polynomial 13,[114, 110, 6],⟨areaIndex (0,3,5),true,(82571/250000)⟩⟩, .regular ⟨.polynomial 35,[14, 103, 96],⟨areaIndex (1,2,3),true,(157253/500000)⟩⟩,
   .regular ⟨.polynomial 36,[102, 10, 85],⟨areaIndex (1,4,5),true,(291359/1000000)⟩⟩, .regular ⟨.polynomial 37,[50, 98, 18],⟨areaIndex (3,5,7),false,(256201/500000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 94, 87],⟨areaIndex (2,4,5),true,(159167/500000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (1,2,5),true,(157253/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(157253/500000)⟩, ⟨areaIndex (2,4,5),true,(159167/500000)⟩, ⟨areaIndex (3,5,7),false,(256201/500000)⟩,
   ⟨areaIndex (1,4,5),true,(291359/1000000)⟩, ⟨areaIndex (1,2,3),true,(157253/500000)⟩, ⟨areaIndex (0,3,5),true,(82571/250000)⟩,
   ⟨areaIndex (2,4,8),true,(66167/500000)⟩, ⟨areaIndex (0,8,9),true,(49053/500000)⟩, ⟨areaIndex (0,3,7),true,(31577/250000)⟩,
   ⟨areaIndex (5,7,9),true,(8857/62500)⟩, ⟨areaIndex (0,2,8),true,(8717/62500)⟩, ⟨areaIndex (3,5,9),true,(10753/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[30],⟨areaIndex (3,4,5),false,(140141/500000)⟩⟩, .regular ⟨.polynomial 19,[23],⟨areaIndex (2,4,5),false,(335351/500000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,4),false,(340833/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[89, 109, 121, 37, 122, 20, 95],⟨areaIndex (3,8,9),true,(48751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[88, 22, 118, 24, 130, 85, 81],⟨areaIndex (1,5,7),false,(390159/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[89, 23, 119, 25, 32, 27, 97],⟨areaIndex (3,4,7),true,(19689/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[90, 24, 120, 26, 11, 36, 17],⟨areaIndex (3,5,7),true,(111221/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[91, 25, 121, 27, 127, 49, 3],⟨areaIndex (3,7,8),true,(125519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[91, 20, 124, 128, 47, 116, 46],⟨areaIndex (1,7,8),true,(61661/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[92, 21, 125, 129, 123, 99, 18],⟨areaIndex (7,8,9),true,(491/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[92, 111, 118, 29, 44, 20, 130],⟨areaIndex (0,7,8),true,(25753/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[90, 100, 25, 117, 15, 33, 41],⟨areaIndex (2,3,8),true,(182887/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(182887/500000)⟩, ⟨areaIndex (0,7,8),true,(25753/250000)⟩, ⟨areaIndex (7,8,9),true,(491/5000)⟩,
   ⟨areaIndex (1,7,8),true,(61661/500000)⟩, ⟨areaIndex (3,7,8),true,(125519/1000000)⟩, ⟨areaIndex (3,5,7),true,(111221/500000)⟩,
   ⟨areaIndex (3,4,7),true,(19689/125000)⟩, ⟨areaIndex (1,5,7),false,(390159/500000)⟩, ⟨areaIndex (3,8,9),true,(48751/500000)⟩,
   ⟨areaIndex (2,3,4),false,(340833/500000)⟩, ⟨areaIndex (2,4,5),false,(335351/500000)⟩, ⟨areaIndex (3,4,5),false,(140141/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[91, 101, 26, 118, 31, 110, 33],⟨areaIndex (2,7,8),true,(61329/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[8, 101, 4, 27, 30, 24, 103],⟨areaIndex (3,8,9),true,(49487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[11, 8, 112, 115, 143, 142, 42],⟨areaIndex (0,1,7),true,(133499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 9, 113, 116, 15, 124, 18],⟨areaIndex (1,5,7),true,(169859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[69, 9, 37, 117, 20, 16],⟨areaIndex (1,2,7),true,(34207/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[70, 10, 38, 118, 70],⟨areaIndex (2,5,7),false,(295779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[71, 11, 39, 119, 15, 17],⟨areaIndex (3,4,7),false,(413841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[17, 108, 115, 25, 148, 47, 145],⟨areaIndex (0,1,8),true,(122117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 108, 7, 116, 42, 114, 14],⟨areaIndex (3,4,8),true,(14029/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 109, 8, 117, 51, 14],⟨areaIndex (3,5,8),true,(74059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 110, 9, 118, 51, 31],⟨areaIndex (5,8,9),true,(32977/250000)⟩⟩, .regular ⟨.polynomial 20,[15, 111],⟨areaIndex (2,3,5),true,(725369/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(725369/1000000)⟩, ⟨areaIndex (5,8,9),true,(32977/250000)⟩, ⟨areaIndex (3,5,8),true,(74059/500000)⟩,
   ⟨areaIndex (3,4,8),true,(14029/100000)⟩, ⟨areaIndex (0,1,8),true,(122117/1000000)⟩, ⟨areaIndex (3,4,7),false,(413841/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(295779/500000)⟩, ⟨areaIndex (1,2,7),true,(34207/250000)⟩, ⟨areaIndex (1,5,7),true,(169859/500000)⟩,
   ⟨areaIndex (0,1,7),true,(133499/1000000)⟩, ⟨areaIndex (3,8,9),true,(49487/500000)⟩, ⟨areaIndex (2,7,8),true,(61329/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[112, 14],⟨areaIndex (2,5,9),true,(13961/20000)⟩⟩, .regular ⟨.polynomial 22,[5, 143, 131],⟨areaIndex (0,1,4),true,(308117/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[146, 144, 5],⟨areaIndex (0,3,4),true,(32629/100000)⟩⟩, .regular ⟨.polynomial 24,[147, 143, 5],⟨areaIndex (0,3,5),true,(167059/500000)⟩⟩,
   .regular ⟨.polynomial 25,[144, 17, 116],⟨areaIndex (0,5,7),true,(72253/250000)⟩⟩, .regular ⟨.polynomial 26,[145, 36, 6],⟨areaIndex (0,5,9),true,(161507/500000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 138, 131],⟨areaIndex (1,2,3),true,(80707/250000)⟩⟩, .regular ⟨.polynomial 28,[132, 129, 25],⟨areaIndex (2,3,4),true,(42939/125000)⟩⟩,
   .regular ⟨.polynomial 29,[128, 19, 120],⟨areaIndex (2,5,7),true,(154329/500000)⟩⟩, .regular ⟨.polynomial 2,[156, 0, 48, 134, 86],⟨areaIndex (0,2,7),true,(17189/125000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 1, 34, 135, 87],⟨areaIndex (1,2,7),true,(35527/250000)⟩⟩, .regular ⟨.polynomial 3,[136, 10, 135, 2, 88],⟨areaIndex (2,7,9),true,(103223/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(103223/1000000)⟩, ⟨areaIndex (1,2,7),true,(35527/250000)⟩, ⟨areaIndex (0,2,7),true,(17189/125000)⟩,
   ⟨areaIndex (2,5,7),true,(154329/500000)⟩, ⟨areaIndex (2,3,4),true,(42939/125000)⟩, ⟨areaIndex (1,2,3),true,(80707/250000)⟩,
   ⟨areaIndex (0,5,9),true,(161507/500000)⟩, ⟨areaIndex (0,5,7),true,(72253/250000)⟩, ⟨areaIndex (0,3,5),true,(167059/500000)⟩,
   ⟨areaIndex (0,3,4),true,(32629/100000)⟩, ⟨areaIndex (0,1,4),true,(308117/1000000)⟩, ⟨areaIndex (2,5,9),true,(13961/20000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[9, 126, 44, 128, 17],⟨areaIndex (0,3,9),true,(101709/1000000)⟩⟩, .regular ⟨.polynomial 5,[146, 127, 145, 48, 39],⟨areaIndex (1,3,9),true,(8101/62500)⟩⟩,
   .regular ⟨.polynomial 6,[14, 130, 138, 132, 35],⟨areaIndex (3,5,9),true,(2233/20000)⟩⟩, .regular ⟨.polynomial 31,[165, 15, 11, 39, 119],⟨areaIndex (0,2,5),true,(174271/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[40, 18, 149, 136, 93],⟨areaIndex (1,5,8),true,(2839/25000)⟩⟩, .regular ⟨.polynomial 8,[17, 129, 137, 34, 23],⟨areaIndex (3,5,8),true,(149007/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 158, 18, 22, 42, 162, 122],⟨areaIndex (0,2,8),true,(74667/500000)⟩⟩, .regular ⟨.polynomial 11,[14, 143, 157, 19, 13, 144, 128],⟨areaIndex (5,7,9),true,(36053/250000)⟩⟩,
   .regular ⟨.polynomial 33,[134, 4, 158, 20, 7, 11, 116],⟨areaIndex (0,3,7),true,(132333/1000000)⟩⟩, .regular ⟨.polynomial 34,[165, 20, 31, 5, 8, 141, 98],⟨areaIndex (0,8,9),true,(5051/50000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 135, 22, 152, 46, 25, 126],⟨areaIndex (2,4,8),true,(8939/62500)⟩⟩, .regular ⟨.polynomial 39,[13, 2, 148],⟨areaIndex (0,2,3),true,(72569/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(72569/200000)⟩, ⟨areaIndex (2,4,8),true,(8939/62500)⟩, ⟨areaIndex (0,8,9),true,(5051/50000)⟩,
   ⟨areaIndex (0,3,7),true,(132333/1000000)⟩, ⟨areaIndex (5,7,9),true,(36053/250000)⟩, ⟨areaIndex (0,2,8),true,(74667/500000)⟩,
   ⟨areaIndex (3,5,8),true,(149007/1000000)⟩, ⟨areaIndex (1,5,8),true,(2839/25000)⟩, ⟨areaIndex (0,2,5),true,(174271/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(2233/20000)⟩, ⟨areaIndex (1,3,9),true,(8101/62500)⟩, ⟨areaIndex (0,3,9),true,(101709/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[168, 164, 6],⟨areaIndex (0,3,5),true,(335007/1000000)⟩⟩, .regular ⟨.polynomial 35,[14, 157, 150],⟨areaIndex (1,2,3),true,(82027/250000)⟩⟩,
   .regular ⟨.polynomial 37,[103, 151, 17],⟨areaIndex (3,5,7),false,(252671/500000)⟩⟩, .regular ⟨.polynomial 14,[4, 147, 140],⟨areaIndex (2,4,5),true,(5141/15625)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(82027/250000)⟩⟩, .regular ⟨.polynomial 18,[29],⟨areaIndex (3,4,5),false,(274631/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[22],⟨areaIndex (2,4,5),false,(82061/125000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,4),false,(10484/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[142, 162, 174, 36, 19, 18, 148],⟨areaIndex (3,8,9),true,(24903/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[141, 21, 171, 23, 183, 138, 134],⟨areaIndex (1,5,7),false,(97387/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[142, 22, 172, 24, 31, 26, 150],⟨areaIndex (3,4,7),true,(40317/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[143, 23, 173, 25, 10, 35, 20],⟨areaIndex (3,5,7),true,(227113/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(227113/1000000)⟩, ⟨areaIndex (3,4,7),true,(40317/250000)⟩, ⟨areaIndex (1,5,7),false,(97387/125000)⟩,
   ⟨areaIndex (3,8,9),true,(24903/250000)⟩, ⟨areaIndex (2,3,4),false,(10484/15625)⟩, ⟨areaIndex (2,4,5),false,(82061/125000)⟩,
   ⟨areaIndex (3,4,5),false,(274631/1000000)⟩, ⟨areaIndex (1,2,5),true,(82027/250000)⟩, ⟨areaIndex (2,4,5),true,(5141/15625)⟩,
   ⟨areaIndex (3,5,7),false,(252671/500000)⟩, ⟨areaIndex (1,2,3),true,(82027/250000)⟩, ⟨areaIndex (0,3,5),true,(335007/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[144, 24, 174, 26, 180, 48, 3],⟨areaIndex (3,7,8),true,(130863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[144, 19, 177, 181, 46, 169, 45],⟨areaIndex (1,7,8),true,(25253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[145, 20, 178, 182, 176, 152, 18],⟨areaIndex (7,8,9),true,(98467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[145, 164, 171, 28, 43, 20, 183],⟨areaIndex (0,7,8),true,(52571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[143, 153, 23, 170, 14, 32, 40],⟨areaIndex (2,3,8),true,(378659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[144, 154, 24, 171, 30, 163, 32],⟨areaIndex (2,7,8),true,(7823/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[8, 154, 4, 25, 28, 27, 156],⟨areaIndex (3,8,9),true,(100393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[120, 7, 34, 168, 19, 27],⟨areaIndex (0,2,7),true,(141347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[121, 8, 35, 169, 18, 15],⟨areaIndex (1,2,7),true,(1453/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[122, 9, 36, 170, 122],⟨areaIndex (2,5,7),false,(586887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[123, 10, 37, 171, 14, 16],⟨areaIndex (3,4,7),false,(401999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[16, 160, 167, 24, 200, 45, 197],⟨areaIndex (0,1,8),true,(61737/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(61737/500000)⟩, ⟨areaIndex (3,4,7),false,(401999/1000000)⟩, ⟨areaIndex (2,5,7),false,(586887/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(1453/10000)⟩, ⟨areaIndex (0,2,7),true,(141347/1000000)⟩, ⟨areaIndex (3,8,9),true,(100393/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(7823/62500)⟩, ⟨areaIndex (2,3,8),true,(378659/1000000)⟩, ⟨areaIndex (0,7,8),true,(52571/500000)⟩,
   ⟨areaIndex (7,8,9),true,(98467/1000000)⟩, ⟨areaIndex (1,7,8),true,(25253/200000)⟩, ⟨areaIndex (3,7,8),true,(130863/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 160, 6, 168, 40, 166, 13],⟨areaIndex (3,4,8),true,(71757/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 161, 7, 169, 49, 13],⟨areaIndex (3,5,8),true,(150933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 162, 8, 170, 49, 30],⟨areaIndex (5,8,9),true,(133467/1000000)⟩⟩, .regular ⟨.polynomial 20,[14, 163],⟨areaIndex (2,3,5),true,(730713/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[164, 13],⟨areaIndex (2,5,9),true,(698317/1000000)⟩⟩, .regular ⟨.polynomial 22,[5, 195, 183],⟨areaIndex (0,1,4),true,(154737/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 33, 179],⟨areaIndex (0,2,3),true,(9167/25000)⟩⟩, .regular ⟨.polynomial 23,[199, 197, 6],⟨areaIndex (0,3,4),true,(164757/500000)⟩⟩,
   .regular ⟨.polynomial 24,[200, 196, 6],⟨areaIndex (0,3,5),true,(336933/1000000)⟩⟩, .regular ⟨.polynomial 25,[197, 17, 169],⟨areaIndex (0,5,7),true,(145571/500000)⟩⟩,
   .regular ⟨.polynomial 26,[198, 36, 7],⟨areaIndex (0,5,9),true,(327487/1000000)⟩⟩, .regular ⟨.polynomial 27,[14, 191, 184],⟨areaIndex (1,2,3),true,(3313/10000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(3313/10000)⟩, ⟨areaIndex (0,5,9),true,(327487/1000000)⟩, ⟨areaIndex (0,5,7),true,(145571/500000)⟩,
   ⟨areaIndex (0,3,5),true,(336933/1000000)⟩, ⟨areaIndex (0,3,4),true,(164757/500000)⟩, ⟨areaIndex (0,2,3),true,(9167/25000)⟩,
   ⟨areaIndex (0,1,4),true,(154737/500000)⟩, ⟨areaIndex (2,5,9),true,(698317/1000000)⟩, ⟨areaIndex (2,3,5),true,(730713/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(133467/1000000)⟩, ⟨areaIndex (3,5,8),true,(150933/1000000)⟩, ⟨areaIndex (3,4,8),true,(71757/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 28,[185, 182, 25],⟨areaIndex (2,3,4),true,(86817/250000)⟩⟩, .regular ⟨.polynomial 29,[181, 19, 173],⟨areaIndex (2,5,7),true,(4862/15625)⟩⟩,
   .regular ⟨.polynomial 2,[7, 0, 46, 187, 139],⟨areaIndex (0,2,7),true,(143667/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 1, 34, 188, 140],⟨areaIndex (1,2,7),true,(147303/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[189, 11, 188, 2, 141],⟨areaIndex (2,7,9),true,(25877/250000)⟩⟩, .regular ⟨.polynomial 38,[9, 179, 44, 181, 18],⟨areaIndex (0,3,9),true,(21369/200000)⟩⟩,
   .regular ⟨.polynomial 5,[199, 180, 198, 51, 39],⟨areaIndex (1,3,9),true,(26437/200000)⟩⟩, .regular ⟨.polynomial 6,[15, 183, 191, 185, 35],⟨areaIndex (3,5,9),true,(114169/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[218, 16, 11, 39, 172],⟨areaIndex (0,2,5),true,(22537/125000)⟩⟩, .regular ⟨.polynomial 32,[40, 19, 202, 189, 146],⟨areaIndex (1,5,8),true,(73/625)⟩⟩,
   .regular ⟨.polynomial 8,[18, 182, 190, 34, 24],⟨areaIndex (3,5,8),true,(7589/50000)⟩⟩, .regular ⟨.polynomial 10,[11, 211, 19, 23, 42, 215, 175],⟨areaIndex (0,2,8),true,(38267/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(38267/250000)⟩, ⟨areaIndex (3,5,8),true,(7589/50000)⟩, ⟨areaIndex (1,5,8),true,(73/625)⟩,
   ⟨areaIndex (0,2,5),true,(22537/125000)⟩, ⟨areaIndex (3,5,9),true,(114169/1000000)⟩, ⟨areaIndex (1,3,9),true,(26437/200000)⟩,
   ⟨areaIndex (0,3,9),true,(21369/200000)⟩, ⟨areaIndex (2,7,9),true,(25877/250000)⟩, ⟨areaIndex (1,2,7),true,(147303/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(143667/1000000)⟩, ⟨areaIndex (2,5,7),true,(4862/15625)⟩, ⟨areaIndex (2,3,4),true,(86817/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 11,[14, 196, 210, 20, 13, 197, 181],⟨areaIndex (5,7,9),true,(145501/1000000)⟩⟩, .regular ⟨.polynomial 33,[187, 4, 211, 21, 7, 11, 169],⟨areaIndex (0,3,7),true,(135681/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[218, 21, 31, 5, 8, 194, 151],⟨areaIndex (0,8,9),true,(51257/500000)⟩⟩, .regular ⟨.polynomial 41,[209, 195, 26, 46, 205, 23, 44],⟨areaIndex (1,3,8),true,(213253/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[208, 196, 39, 47, 0, 14, 153],⟨areaIndex (1,7,8),true,(130037/1000000)⟩⟩, .regular ⟨.polynomial 12,[17, 190, 25, 207, 48, 28, 181],⟨areaIndex (2,4,8),true,(147317/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 4, 203],⟨areaIndex (0,2,3),true,(93087/250000)⟩⟩, .regular ⟨.polynomial 13,[223, 219, 8],⟨areaIndex (0,3,5),true,(16889/50000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 212, 205],⟨areaIndex (1,2,3),true,(333303/1000000)⟩⟩, .regular ⟨.polynomial 37,[158, 206, 19],⟨areaIndex (3,5,7),false,(31427/62500)⟩⟩,
   .regular ⟨.polynomial 14,[4, 202, 195],⟨areaIndex (2,4,5),true,(333317/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(333303/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(333303/1000000)⟩, ⟨areaIndex (2,4,5),true,(333317/1000000)⟩, ⟨areaIndex (3,5,7),false,(31427/62500)⟩,
   ⟨areaIndex (1,2,3),true,(333303/1000000)⟩, ⟨areaIndex (0,3,5),true,(16889/50000)⟩, ⟨areaIndex (0,2,3),true,(93087/250000)⟩,
   ⟨areaIndex (2,4,8),true,(147317/1000000)⟩, ⟨areaIndex (1,7,8),true,(130037/1000000)⟩, ⟨areaIndex (1,3,8),true,(213253/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(51257/500000)⟩, ⟨areaIndex (0,3,7),true,(135681/1000000)⟩, ⟨areaIndex (5,7,9),true,(145501/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 18,[32],⟨areaIndex (3,4,5),false,(269287/1000000)⟩⟩, .regular ⟨.polynomial 19,[24],⟨areaIndex (2,4,5),false,(163183/250000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,4),false,(666683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[197, 217, 229, 39, 21, 20, 203],⟨areaIndex (3,8,9),true,(1574/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[196, 23, 226, 25, 238, 193, 189],⟨areaIndex (1,5,7),false,(38933/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[197, 24, 227, 26, 33, 28, 205],⟨areaIndex (3,4,7),true,(40587/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[198, 25, 228, 27, 10, 38, 22],⟨areaIndex (3,5,7),true,(11507/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[199, 26, 229, 28, 235, 50, 3],⟨areaIndex (3,7,8),true,(132881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[199, 21, 232, 236, 230, 206, 19],⟨areaIndex (7,8,9),true,(24651/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[199, 218, 225, 29, 45, 21, 237],⟨areaIndex (0,7,8),true,(21173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[197, 207, 24, 224, 13, 33, 42],⟨areaIndex (2,3,8),true,(191859/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[198, 208, 25, 225, 31, 217, 33],⟨areaIndex (2,7,8),true,(15763/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(15763/125000)⟩, ⟨areaIndex (2,3,8),true,(191859/500000)⟩, ⟨areaIndex (0,7,8),true,(21173/200000)⟩,
   ⟨areaIndex (7,8,9),true,(24651/250000)⟩, ⟨areaIndex (3,7,8),true,(132881/1000000)⟩, ⟨areaIndex (3,5,7),true,(11507/50000)⟩,
   ⟨areaIndex (3,4,7),true,(40587/250000)⟩, ⟨areaIndex (1,5,7),false,(38933/50000)⟩, ⟨areaIndex (3,8,9),true,(1574/15625)⟩,
   ⟨areaIndex (2,3,4),false,(666683/1000000)⟩, ⟨areaIndex (2,4,5),false,(163183/250000)⟩, ⟨areaIndex (3,4,5),false,(269287/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 208, 19, 26, 29, 28, 210],⟨areaIndex (3,8,9),true,(20243/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[174, 6, 35, 222, 18, 28],⟨areaIndex (0,2,7),true,(146229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[175, 7, 36, 223, 17, 14],⟨areaIndex (1,2,7),true,(148523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[176, 8, 37, 224, 176],⟨areaIndex (2,5,7),false,(29193/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[177, 9, 38, 225, 13, 15],⟨areaIndex (3,4,7),false,(79443/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[15, 214, 221, 23, 254, 47, 251],⟨areaIndex (0,1,8),true,(61921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 214, 6, 222, 41, 220, 12],⟨areaIndex (3,4,8),true,(144547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 215, 7, 223, 51, 12],⟨areaIndex (3,5,8),true,(153049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 216, 8, 224, 51, 31],⟨areaIndex (5,8,9),true,(134407/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 217],⟨areaIndex (2,3,5),true,(732731/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[218, 13],⟨areaIndex (2,5,9),true,(349227/500000)⟩⟩, .regular ⟨.polynomial 22,[5, 249, 237],⟨areaIndex (0,1,4),true,(154921/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(154921/500000)⟩, ⟨areaIndex (2,5,9),true,(349227/500000)⟩, ⟨areaIndex (2,3,5),true,(732731/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(134407/1000000)⟩, ⟨areaIndex (3,5,8),true,(153049/1000000)⟩, ⟨areaIndex (3,4,8),true,(144547/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(61921/500000)⟩, ⟨areaIndex (3,4,7),false,(79443/200000)⟩, ⟨areaIndex (2,5,7),false,(29193/50000)⟩,
   ⟨areaIndex (1,2,7),true,(148523/1000000)⟩, ⟨areaIndex (0,2,7),true,(146229/1000000)⟩, ⟨areaIndex (3,8,9),true,(20243/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 40,[10, 34, 233],⟨areaIndex (0,2,3),true,(37491/100000)⟩⟩, .regular ⟨.polynomial 23,[253, 251, 6],⟨areaIndex (0,3,4),true,(330547/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[254, 250, 6],⟨areaIndex (0,3,5),true,(339049/1000000)⟩⟩, .regular ⟨.polynomial 25,[251, 17, 223],⟨areaIndex (0,5,7),true,(58373/200000)⟩⟩,
   .regular ⟨.polynomial 26,[252, 37, 7],⟨areaIndex (0,5,9),true,(329921/1000000)⟩⟩, .regular ⟨.polynomial 27,[14, 245, 238],⟨areaIndex (1,2,3),true,(334523/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[239, 236, 24],⟨areaIndex (2,3,4),true,(87087/250000)⟩⟩, .regular ⟨.polynomial 29,[235, 19, 227],⟨areaIndex (2,5,7),true,(39013/125000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 0, 47, 241, 193],⟨areaIndex (0,2,7),true,(29499/200000)⟩⟩, .regular ⟨.polynomial 30,[3, 1, 33, 242, 194],⟨areaIndex (1,2,7),true,(74643/500000)⟩⟩,
   .regular ⟨.polynomial 3,[243, 11, 242, 2, 195],⟨areaIndex (2,7,9),true,(51809/500000)⟩⟩, .regular ⟨.polynomial 38,[9, 233, 45, 235, 18],⟨areaIndex (0,3,9),true,(54579/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(54579/500000)⟩, ⟨areaIndex (2,7,9),true,(51809/500000)⟩, ⟨areaIndex (1,2,7),true,(74643/500000)⟩,
   ⟨areaIndex (0,2,7),true,(29499/200000)⟩, ⟨areaIndex (2,5,7),true,(39013/125000)⟩, ⟨areaIndex (2,3,4),true,(87087/250000)⟩,
   ⟨areaIndex (1,2,3),true,(334523/1000000)⟩, ⟨areaIndex (0,5,9),true,(329921/1000000)⟩, ⟨areaIndex (0,5,7),true,(58373/200000)⟩,
   ⟨areaIndex (0,3,5),true,(339049/1000000)⟩, ⟨areaIndex (0,3,4),true,(330547/1000000)⟩, ⟨areaIndex (0,2,3),true,(37491/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 5,[253, 234, 252, 52, 38],⟨areaIndex (1,3,9),true,(133311/1000000)⟩⟩, .regular ⟨.polynomial 6,[15, 237, 245, 239, 34],⟨areaIndex (3,5,9),true,(57593/500000)⟩⟩,
   .regular ⟨.polynomial 31,[272, 16, 11, 38, 226],⟨areaIndex (0,2,5),true,(91483/500000)⟩⟩, .regular ⟨.polynomial 32,[39, 19, 256, 243, 200],⟨areaIndex (1,5,8),true,(59221/500000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 236, 244, 33, 24],⟨areaIndex (3,5,8),true,(15337/100000)⟩⟩, .regular ⟨.polynomial 10,[11, 265, 19, 23, 41, 269, 229],⟨areaIndex (0,2,8),true,(154383/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 250, 264, 20, 13, 251, 235],⟨areaIndex (5,7,9),true,(146059/1000000)⟩⟩, .regular ⟨.polynomial 33,[241, 4, 265, 21, 7, 11, 223],⟨areaIndex (0,3,7),true,(17141/125000)⟩⟩,
   .regular ⟨.polynomial 34,[272, 21, 31, 5, 8, 248, 205],⟨areaIndex (0,8,9),true,(51613/500000)⟩⟩, .regular ⟨.polynomial 41,[263, 249, 26, 45, 259, 23, 43],⟨areaIndex (1,3,8),true,(216437/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[262, 250, 38, 46, 0, 14, 207],⟨areaIndex (1,7,8),true,(132843/1000000)⟩⟩, .regular ⟨.polynomial 12,[17, 244, 25, 261, 47, 28, 235],⟨areaIndex (2,4,8),true,(14891/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(14891/100000)⟩, ⟨areaIndex (1,7,8),true,(132843/1000000)⟩, ⟨areaIndex (1,3,8),true,(216437/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(51613/500000)⟩, ⟨areaIndex (0,3,7),true,(17141/125000)⟩, ⟨areaIndex (5,7,9),true,(146059/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(154383/1000000)⟩, ⟨areaIndex (3,5,8),true,(15337/100000)⟩, ⟨areaIndex (1,5,8),true,(59221/500000)⟩,
   ⟨areaIndex (0,2,5),true,(91483/500000)⟩, ⟨areaIndex (3,5,9),true,(57593/500000)⟩, ⟨areaIndex (1,3,9),true,(133311/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[15, 4, 257],⟨areaIndex (0,2,3),true,(377623/1000000)⟩⟩, .regular ⟨.polynomial 13,[277, 273, 8],⟨areaIndex (0,3,5),true,(33937/100000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 266, 259],⟨areaIndex (1,2,3),true,(167643/500000)⟩⟩, .regular ⟨.polynomial 37,[212, 260, 19],⟨areaIndex (3,5,7),false,(62737/125000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 256, 249],⟨areaIndex (2,4,5),true,(33491/100000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(167643/500000)⟩⟩,
   .regular ⟨.polynomial 18,[32],⟨areaIndex (3,4,5),false,(267269/1000000)⟩⟩, .regular ⟨.polynomial 19,[24],⟨areaIndex (2,4,5),false,(162913/250000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,4),false,(66509/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[251, 271, 283, 39, 21, 20, 257],⟨areaIndex (3,8,9),true,(50619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[250, 23, 280, 25, 292, 247, 243],⟨areaIndex (1,5,7),false,(778491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[251, 24, 281, 26, 33, 28, 259],⟨areaIndex (3,4,7),true,(32537/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(32537/200000)⟩, ⟨areaIndex (1,5,7),false,(778491/1000000)⟩, ⟨areaIndex (3,8,9),true,(50619/500000)⟩,
   ⟨areaIndex (2,3,4),false,(66509/100000)⟩, ⟨areaIndex (2,4,5),false,(162913/250000)⟩, ⟨areaIndex (3,4,5),false,(267269/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(167643/500000)⟩, ⟨areaIndex (2,4,5),true,(33491/100000)⟩, ⟨areaIndex (3,5,7),false,(62737/125000)⟩,
   ⟨areaIndex (1,2,3),true,(167643/500000)⟩, ⟨areaIndex (0,3,5),true,(33937/100000)⟩, ⟨areaIndex (0,2,3),true,(377623/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[252, 25, 282, 27, 10, 38, 22],⟨areaIndex (3,5,7),true,(57853/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[253, 26, 283, 28, 289, 50, 3],⟨areaIndex (3,7,8),true,(33427/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[253, 21, 286, 290, 284, 260, 19],⟨areaIndex (7,8,9),true,(12333/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[253, 272, 279, 29, 45, 21, 291],⟨areaIndex (0,7,8),true,(13263/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[251, 261, 24, 278, 13, 33, 42],⟨areaIndex (2,3,8),true,(96399/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[252, 262, 25, 279, 31, 271, 33],⟨areaIndex (2,7,8),true,(126459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 262, 19, 26, 29, 28, 264],⟨areaIndex (3,8,9),true,(101601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[228, 6, 35, 276, 18, 28],⟨areaIndex (0,2,7),true,(74351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[229, 7, 36, 277, 17, 14],⟨areaIndex (1,2,7),true,(18719/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[230, 8, 37, 278, 230],⟨areaIndex (2,5,7),false,(145647/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[231, 9, 38, 279, 13, 15],⟨areaIndex (3,4,7),false,(197719/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[15, 268, 275, 23, 308, 47, 305],⟨areaIndex (0,1,8),true,(61973/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(61973/500000)⟩, ⟨areaIndex (3,4,7),false,(197719/500000)⟩, ⟨areaIndex (2,5,7),false,(145647/250000)⟩,
   ⟨areaIndex (1,2,7),true,(18719/125000)⟩, ⟨areaIndex (0,2,7),true,(74351/500000)⟩, ⟨areaIndex (3,8,9),true,(101601/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(126459/1000000)⟩, ⟨areaIndex (2,3,8),true,(96399/250000)⟩, ⟨areaIndex (0,7,8),true,(13263/125000)⟩,
   ⟨areaIndex (7,8,9),true,(12333/125000)⟩, ⟨areaIndex (3,7,8),true,(33427/250000)⟩, ⟨areaIndex (3,5,7),true,(57853/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 268, 6, 276, 41, 274, 12],⟨areaIndex (3,4,8),true,(28977/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 269, 7, 277, 51, 12],⟨areaIndex (3,5,8),true,(38477/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 270, 8, 278, 51, 31],⟨areaIndex (5,8,9),true,(134811/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 271],⟨areaIndex (2,3,5),true,(366779/500000)⟩⟩,
   .regular ⟨.polynomial 21,[272, 13],⟨areaIndex (2,5,9),true,(349257/500000)⟩⟩, .regular ⟨.polynomial 22,[5, 303, 291],⟨areaIndex (0,1,4),true,(154973/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 34, 287],⟨areaIndex (0,2,3),true,(37883/100000)⟩⟩, .regular ⟨.polynomial 23,[307, 305, 6],⟨areaIndex (0,3,4),true,(66177/200000)⟩⟩,
   .regular ⟨.polynomial 24,[308, 304, 6],⟨areaIndex (0,3,5),true,(84977/250000)⟩⟩, .regular ⟨.polynomial 25,[305, 17, 277],⟨areaIndex (0,5,7),true,(36513/125000)⟩⟩,
   .regular ⟨.polynomial 26,[306, 37, 7],⟨areaIndex (0,5,9),true,(331037/1000000)⟩⟩, .regular ⟨.polynomial 27,[14, 299, 292],⟨areaIndex (1,2,3),true,(41969/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(41969/125000)⟩, ⟨areaIndex (0,5,9),true,(331037/1000000)⟩, ⟨areaIndex (0,5,7),true,(36513/125000)⟩,
   ⟨areaIndex (0,3,5),true,(84977/250000)⟩, ⟨areaIndex (0,3,4),true,(66177/200000)⟩, ⟨areaIndex (0,2,3),true,(37883/100000)⟩,
   ⟨areaIndex (0,1,4),true,(154973/500000)⟩, ⟨areaIndex (2,5,9),true,(349257/500000)⟩, ⟨areaIndex (2,3,5),true,(366779/500000)⟩,
   ⟨areaIndex (5,8,9),true,(134811/1000000)⟩, ⟨areaIndex (3,5,8),true,(38477/250000)⟩, ⟨areaIndex (3,4,8),true,(28977/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[293, 290, 24],⟨areaIndex (2,3,4),true,(69737/200000)⟩⟩, .regular ⟨.polynomial 29,[289, 19, 281],⟨areaIndex (2,5,7),true,(312459/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 0, 47, 295, 247],⟨areaIndex (0,2,7),true,(74633/500000)⟩⟩, .regular ⟨.polynomial 30,[3, 1, 33, 296, 248],⟨areaIndex (1,2,7),true,(37511/250000)⟩⟩,
   .regular ⟨.polynomial 3,[297, 11, 296, 2, 249],⟨areaIndex (2,7,9),true,(5183/50000)⟩⟩, .regular ⟨.polynomial 38,[9, 287, 45, 289, 18],⟨areaIndex (0,3,9),true,(27517/250000)⟩⟩,
   .regular ⟨.polynomial 5,[307, 288, 306, 52, 38],⟨areaIndex (1,3,9),true,(33437/250000)⟩⟩, .regular ⟨.polynomial 6,[15, 291, 299, 293, 34],⟨areaIndex (3,5,9),true,(57789/500000)⟩⟩,
   .regular ⟨.polynomial 31,[326, 16, 11, 38, 280],⟨areaIndex (0,2,5),true,(92007/500000)⟩⟩, .regular ⟨.polynomial 32,[39, 19, 310, 297, 254],⟨areaIndex (1,5,8),true,(59547/500000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 290, 298, 33, 24],⟨areaIndex (3,5,8),true,(3851/25000)⟩⟩, .regular ⟨.polynomial 10,[11, 319, 19, 23, 41, 323, 283],⟨areaIndex (0,2,8),true,(30973/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(30973/200000)⟩, ⟨areaIndex (3,5,8),true,(3851/25000)⟩, ⟨areaIndex (1,5,8),true,(59547/500000)⟩,
   ⟨areaIndex (0,2,5),true,(92007/500000)⟩, ⟨areaIndex (3,5,9),true,(57789/500000)⟩, ⟨areaIndex (1,3,9),true,(33437/250000)⟩,
   ⟨areaIndex (0,3,9),true,(27517/250000)⟩, ⟨areaIndex (2,7,9),true,(5183/50000)⟩, ⟨areaIndex (1,2,7),true,(37511/250000)⟩,
   ⟨areaIndex (0,2,7),true,(74633/500000)⟩, ⟨areaIndex (2,5,7),true,(312459/1000000)⟩, ⟨areaIndex (2,3,4),true,(69737/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 11,[14, 304, 318, 20, 13, 305, 289],⟨areaIndex (5,7,9),true,(73147/500000)⟩⟩, .regular ⟨.polynomial 33,[295, 4, 319, 21, 7, 11, 277],⟨areaIndex (0,3,7),true,(1377/10000)⟩⟩,
   .regular ⟨.polynomial 34,[326, 21, 31, 5, 8, 302, 259],⟨areaIndex (0,8,9),true,(103521/1000000)⟩⟩, .regular ⟨.polynomial 41,[317, 303, 26, 45, 313, 23, 43],⟨areaIndex (1,3,8),true,(217527/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[316, 304, 38, 46, 0, 14, 261],⟨areaIndex (1,7,8),true,(1339/10000)⟩⟩, .regular ⟨.polynomial 12,[17, 298, 25, 315, 47, 28, 289],⟨areaIndex (2,4,8),true,(37377/250000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 4, 311],⟨areaIndex (0,2,3),true,(189983/500000)⟩⟩, .regular ⟨.polynomial 13,[331, 327, 8],⟨areaIndex (0,3,5),true,(8501/25000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 320, 313],⟨areaIndex (1,2,3),true,(84011/250000)⟩⟩, .regular ⟨.polynomial 37,[266, 314, 19],⟨areaIndex (3,5,7),false,(501541/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 310, 303],⟨areaIndex (2,4,5),true,(83877/250000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(84011/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(84011/250000)⟩, ⟨areaIndex (2,4,5),true,(83877/250000)⟩, ⟨areaIndex (3,5,7),false,(501541/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(84011/250000)⟩, ⟨areaIndex (0,3,5),true,(8501/25000)⟩, ⟨areaIndex (0,2,3),true,(189983/500000)⟩,
   ⟨areaIndex (2,4,8),true,(37377/250000)⟩, ⟨areaIndex (1,7,8),true,(1339/10000)⟩, ⟨areaIndex (1,3,8),true,(217527/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(103521/1000000)⟩, ⟨areaIndex (0,3,7),true,(1377/10000)⟩, ⟨areaIndex (5,7,9),true,(73147/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 18,[32],⟨areaIndex (3,4,5),false,(133221/500000)⟩⟩, .regular ⟨.polynomial 19,[24],⟨areaIndex (2,4,5),false,(130263/200000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,4),false,(166123/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[303, 22, 333, 24, 345, 300, 296],⟨areaIndex (1,5,7),false,(778427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[304, 23, 334, 25, 32, 27, 312],⟨areaIndex (3,4,7),true,(32559/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[305, 24, 335, 26, 9, 37, 21],⟨areaIndex (3,5,7),true,(231917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[306, 25, 336, 27, 342, 49, 47],⟨areaIndex (3,7,8),true,(134059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[306, 20, 339, 343, 337, 313, 18],⟨areaIndex (7,8,9),true,(98689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[306, 325, 332, 28, 44, 20, 344],⟨areaIndex (0,7,8),true,(26547/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[304, 314, 23, 331, 12, 32, 41],⟨areaIndex (2,3,8),true,(96577/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[305, 315, 24, 332, 30, 324, 32],⟨areaIndex (2,7,8),true,(63297/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 315, 18, 25, 28, 27, 317],⟨areaIndex (3,8,9),true,(101751/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(101751/1000000)⟩, ⟨areaIndex (2,7,8),true,(63297/500000)⟩, ⟨areaIndex (2,3,8),true,(96577/250000)⟩,
   ⟨areaIndex (0,7,8),true,(26547/250000)⟩, ⟨areaIndex (7,8,9),true,(98689/1000000)⟩, ⟨areaIndex (3,7,8),true,(134059/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(231917/1000000)⟩, ⟨areaIndex (3,4,7),true,(32559/200000)⟩, ⟨areaIndex (1,5,7),false,(778427/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(166123/250000)⟩, ⟨areaIndex (2,4,5),false,(130263/200000)⟩, ⟨areaIndex (3,4,5),false,(133221/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[281, 6, 34, 329, 17, 27],⟨areaIndex (0,2,7),true,(29953/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[282, 7, 35, 330, 16, 13],⟨areaIndex (1,2,7),true,(75111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[283, 8, 36, 331, 283],⟨areaIndex (2,5,7),false,(582083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[284, 9, 37, 332, 12, 14],⟨areaIndex (3,4,7),false,(197381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 321, 328, 22, 361, 46, 358],⟨areaIndex (0,1,8),true,(123977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 321, 6, 329, 40, 327, 12],⟨areaIndex (3,4,8),true,(72501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 322, 7, 330, 50, 12],⟨areaIndex (3,5,8),true,(77127/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 323, 8, 331, 50, 30],⟨areaIndex (5,8,9),true,(5399/40000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 324],⟨areaIndex (2,3,5),true,(733909/1000000)⟩⟩, .regular ⟨.polynomial 21,[325, 13],⟨areaIndex (2,5,9),true,(698539/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 356, 344],⟨areaIndex (0,1,4),true,(309977/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 33, 340],⟨areaIndex (0,2,3),true,(76093/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(76093/200000)⟩, ⟨areaIndex (0,1,4),true,(309977/1000000)⟩, ⟨areaIndex (2,5,9),true,(698539/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(733909/1000000)⟩, ⟨areaIndex (5,8,9),true,(5399/40000)⟩, ⟨areaIndex (3,5,8),true,(77127/500000)⟩,
   ⟨areaIndex (3,4,8),true,(72501/500000)⟩, ⟨areaIndex (0,1,8),true,(123977/1000000)⟩, ⟨areaIndex (3,4,7),false,(197381/500000)⟩,
   ⟨areaIndex (2,5,7),false,(582083/1000000)⟩, ⟨areaIndex (1,2,7),true,(75111/500000)⟩, ⟨areaIndex (0,2,7),true,(29953/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 23,[360, 358, 6],⟨areaIndex (0,3,4),true,(165501/500000)⟩⟩, .regular ⟨.polynomial 24,[361, 357, 6],⟨areaIndex (0,3,5),true,(170127/500000)⟩⟩,
   .regular ⟨.polynomial 25,[358, 17, 330],⟨areaIndex (0,5,7),true,(73047/250000)⟩⟩, .regular ⟨.polynomial 26,[359, 36, 7],⟨areaIndex (0,5,9),true,(41437/125000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 352, 345],⟨areaIndex (1,2,3),true,(168111/500000)⟩⟩, .regular ⟨.polynomial 28,[346, 343, 24],⟨areaIndex (2,3,4),true,(69759/200000)⟩⟩,
   .regular ⟨.polynomial 29,[342, 19, 334],⟨areaIndex (2,5,7),true,(156297/500000)⟩⟩, .regular ⟨.polynomial 2,[7, 0, 46, 348, 300],⟨areaIndex (0,2,7),true,(149993/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 1, 32, 349, 301],⟨areaIndex (1,2,7),true,(75167/500000)⟩⟩, .regular ⟨.polynomial 3,[350, 11, 349, 2, 302],⟨areaIndex (2,7,9),true,(103677/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 340, 44, 342, 18],⟨areaIndex (0,3,9),true,(110419/1000000)⟩⟩, .regular ⟨.polynomial 5,[360, 341, 359, 51, 37],⟨areaIndex (1,3,9),true,(26783/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(26783/200000)⟩, ⟨areaIndex (0,3,9),true,(110419/1000000)⟩, ⟨areaIndex (2,7,9),true,(103677/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(75167/500000)⟩, ⟨areaIndex (0,2,7),true,(149993/1000000)⟩, ⟨areaIndex (2,5,7),true,(156297/500000)⟩,
   ⟨areaIndex (2,3,4),true,(69759/200000)⟩, ⟨areaIndex (1,2,3),true,(168111/500000)⟩, ⟨areaIndex (0,5,9),true,(41437/125000)⟩,
   ⟨areaIndex (0,5,7),true,(73047/250000)⟩, ⟨areaIndex (0,3,5),true,(170127/500000)⟩, ⟨areaIndex (0,3,4),true,(165501/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 6,[15, 344, 352, 346, 33],⟨areaIndex (3,5,9),true,(115731/1000000)⟩⟩, .regular ⟨.polynomial 31,[379, 16, 11, 37, 333],⟨areaIndex (0,2,5),true,(23053/125000)⟩⟩,
   .regular ⟨.polynomial 32,[38, 19, 363, 350, 307],⟨areaIndex (1,5,8),true,(119351/1000000)⟩⟩, .regular ⟨.polynomial 8,[18, 343, 351, 33, 24],⟨areaIndex (3,5,8),true,(154311/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 372, 19, 23, 40, 376, 336],⟨areaIndex (0,2,8),true,(155047/1000000)⟩⟩, .regular ⟨.polynomial 11,[14, 357, 371, 20, 13, 358, 342],⟨areaIndex (5,7,9),true,(14639/100000)⟩⟩,
   .regular ⟨.polynomial 33,[348, 4, 372, 21, 7, 11, 330],⟨areaIndex (0,3,7),true,(34481/250000)⟩⟩, .regular ⟨.polynomial 34,[379, 21, 31, 5, 8, 355, 312],⟨areaIndex (0,8,9),true,(25909/250000)⟩⟩,
   .regular ⟨.polynomial 41,[370, 356, 26, 44, 366, 23, 42],⟨areaIndex (1,3,8),true,(217919/1000000)⟩⟩, .regular ⟨.polynomial 42,[369, 357, 38, 45, 0, 14, 314],⟨areaIndex (1,7,8),true,(134309/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 351, 25, 368, 46, 28, 342],⟨areaIndex (2,4,8),true,(29947/200000)⟩⟩, .regular ⟨.polynomial 39,[15, 4, 364],⟨areaIndex (0,2,3),true,(380917/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(380917/1000000)⟩, ⟨areaIndex (2,4,8),true,(29947/200000)⟩, ⟨areaIndex (1,7,8),true,(134309/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(217919/1000000)⟩, ⟨areaIndex (0,8,9),true,(25909/250000)⟩, ⟨areaIndex (0,3,7),true,(34481/250000)⟩,
   ⟨areaIndex (5,7,9),true,(14639/100000)⟩, ⟨areaIndex (0,2,8),true,(155047/1000000)⟩, ⟨areaIndex (3,5,8),true,(154311/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(119351/1000000)⟩, ⟨areaIndex (0,2,5),true,(23053/125000)⟩, ⟨areaIndex (3,5,9),true,(115731/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 13,[384, 380, 8],⟨areaIndex (0,3,5),true,(340311/1000000)⟩⟩, .regular ⟨.polynomial 35,[16, 373, 366],⟨areaIndex (1,2,3),true,(168167/500000)⟩⟩,
   .regular ⟨.polynomial 37,[319, 367, 19],⟨areaIndex (3,5,7),false,(250703/500000)⟩⟩, .regular ⟨.polynomial 14,[4, 363, 356],⟨areaIndex (2,4,5),true,(67147/200000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(168167/500000)⟩⟩, .regular ⟨.polynomial 18,[32],⟨areaIndex (3,4,5),false,(266091/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[24],⟨areaIndex (2,4,5),false,(130241/200000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,4),false,(132853/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[356, 22, 386, 24, 398, 353, 349],⟨areaIndex (1,5,7),false,(778401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[357, 23, 387, 25, 32, 27, 365],⟨areaIndex (3,4,7),true,(162833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[358, 24, 388, 26, 9, 37, 21],⟨areaIndex (3,5,7),true,(5803/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[359, 25, 389, 27, 395, 49, 47],⟨areaIndex (3,7,8),true,(33549/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(33549/250000)⟩, ⟨areaIndex (3,5,7),true,(5803/25000)⟩, ⟨areaIndex (3,4,7),true,(162833/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(778401/1000000)⟩, ⟨areaIndex (2,3,4),false,(132853/200000)⟩, ⟨areaIndex (2,4,5),false,(130241/200000)⟩,
   ⟨areaIndex (3,4,5),false,(266091/1000000)⟩, ⟨areaIndex (1,2,5),true,(168167/500000)⟩, ⟨areaIndex (2,4,5),true,(67147/200000)⟩,
   ⟨areaIndex (3,5,7),false,(250703/500000)⟩, ⟨areaIndex (1,2,3),true,(168167/500000)⟩, ⟨areaIndex (0,3,5),true,(340311/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[359, 20, 392, 396, 390, 366, 18],⟨areaIndex (7,8,9),true,(98699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[359, 378, 385, 28, 44, 20, 397],⟨areaIndex (0,7,8),true,(53109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[357, 367, 23, 384, 12, 32, 41],⟨areaIndex (2,3,8),true,(386581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[358, 368, 24, 385, 30, 377, 32],⟨areaIndex (2,7,8),true,(63323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 368, 18, 25, 28, 27, 370],⟨areaIndex (3,8,9),true,(10181/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[334, 6, 34, 382, 17, 27],⟨areaIndex (0,2,7),true,(150191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[335, 7, 35, 383, 16, 13],⟨areaIndex (1,2,7),true,(75201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[336, 8, 36, 384, 336],⟨areaIndex (2,5,7),false,(14547/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[337, 9, 37, 385, 12, 14],⟨areaIndex (3,4,7),false,(197251/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 374, 381, 22, 414, 46, 411],⟨areaIndex (0,1,8),true,(61993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 374, 6, 382, 40, 380, 12],⟨areaIndex (3,4,8),true,(36261/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 375, 7, 383, 50, 12],⟨areaIndex (3,5,8),true,(154397/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(154397/1000000)⟩, ⟨areaIndex (3,4,8),true,(36261/250000)⟩, ⟨areaIndex (0,1,8),true,(61993/500000)⟩,
   ⟨areaIndex (3,4,7),false,(197251/500000)⟩, ⟨areaIndex (2,5,7),false,(14547/25000)⟩, ⟨areaIndex (1,2,7),true,(75201/500000)⟩,
   ⟨areaIndex (0,2,7),true,(150191/1000000)⟩, ⟨areaIndex (3,8,9),true,(10181/100000)⟩, ⟨areaIndex (2,7,8),true,(63323/500000)⟩,
   ⟨areaIndex (2,3,8),true,(386581/1000000)⟩, ⟨areaIndex (0,7,8),true,(53109/500000)⟩, ⟨areaIndex (7,8,9),true,(98699/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 376, 8, 384, 50, 30],⟨areaIndex (5,8,9),true,(67521/500000)⟩⟩, .regular ⟨.polynomial 20,[13, 377],⟨areaIndex (2,3,5),true,(367023/500000)⟩⟩,
   .regular ⟨.polynomial 21,[378, 13],⟨areaIndex (2,5,9),true,(698549/1000000)⟩⟩, .regular ⟨.polynomial 22,[5, 409, 397],⟨areaIndex (0,1,4),true,(154993/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 33, 393],⟨areaIndex (0,2,3),true,(76223/200000)⟩⟩, .regular ⟨.polynomial 23,[413, 411, 6],⟨areaIndex (0,3,4),true,(82761/250000)⟩⟩,
   .regular ⟨.polynomial 24,[414, 410, 6],⟨areaIndex (0,3,5),true,(340397/1000000)⟩⟩, .regular ⟨.polynomial 25,[411, 17, 383],⟨areaIndex (0,5,7),true,(146109/500000)⟩⟩,
   .regular ⟨.polynomial 26,[412, 36, 7],⟨areaIndex (0,5,9),true,(165839/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 405, 398],⟨areaIndex (1,2,3),true,(168201/500000)⟩⟩,
   .regular ⟨.polynomial 28,[399, 396, 24],⟨areaIndex (2,3,4),true,(348833/1000000)⟩⟩, .regular ⟨.polynomial 29,[395, 19, 387],⟨areaIndex (2,5,7),true,(156323/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(156323/500000)⟩, ⟨areaIndex (2,3,4),true,(348833/1000000)⟩, ⟨areaIndex (1,2,3),true,(168201/500000)⟩,
   ⟨areaIndex (0,5,9),true,(165839/500000)⟩, ⟨areaIndex (0,5,7),true,(146109/500000)⟩, ⟨areaIndex (0,3,5),true,(340397/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(82761/250000)⟩, ⟨areaIndex (0,2,3),true,(76223/200000)⟩, ⟨areaIndex (0,1,4),true,(154993/500000)⟩,
   ⟨areaIndex (2,5,9),true,(698549/1000000)⟩, ⟨areaIndex (2,3,5),true,(367023/500000)⟩, ⟨areaIndex (5,8,9),true,(67521/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 2,[7, 0, 46, 401, 353],⟨areaIndex (0,2,7),true,(150281/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 1, 32, 402, 354],⟨areaIndex (1,2,7),true,(30089/200000)⟩⟩,
   .regular ⟨.polynomial 3,[403, 11, 402, 2, 355],⟨areaIndex (2,7,9),true,(103683/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 393, 44, 395, 18],⟨areaIndex (0,3,9),true,(55277/500000)⟩⟩,
   .regular ⟨.polynomial 5,[413, 394, 412, 51, 37],⟨areaIndex (1,3,9),true,(6699/50000)⟩⟩, .regular ⟨.polynomial 6,[15, 397, 405, 399, 33],⟨areaIndex (3,5,9),true,(11579/100000)⟩⟩,
   .regular ⟨.polynomial 31,[432, 16, 11, 37, 386],⟨areaIndex (0,2,5),true,(36917/200000)⟩⟩, .regular ⟨.polynomial 32,[38, 19, 416, 403, 360],⟨areaIndex (1,5,8),true,(119453/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 396, 404, 33, 24],⟨areaIndex (3,5,8),true,(154419/1000000)⟩⟩, .regular ⟨.polynomial 10,[11, 425, 19, 23, 40, 429, 389],⟨areaIndex (0,2,8),true,(31023/200000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 410, 424, 20, 13, 411, 395],⟨areaIndex (5,7,9),true,(36607/250000)⟩⟩, .regular ⟨.polynomial 33,[401, 4, 425, 21, 7, 11, 383],⟨areaIndex (0,3,7),true,(34503/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(34503/250000)⟩, ⟨areaIndex (5,7,9),true,(36607/250000)⟩, ⟨areaIndex (0,2,8),true,(31023/200000)⟩,
   ⟨areaIndex (3,5,8),true,(154419/1000000)⟩, ⟨areaIndex (1,5,8),true,(119453/1000000)⟩, ⟨areaIndex (0,2,5),true,(36917/200000)⟩,
   ⟨areaIndex (3,5,9),true,(11579/100000)⟩, ⟨areaIndex (1,3,9),true,(6699/50000)⟩, ⟨areaIndex (0,3,9),true,(55277/500000)⟩,
   ⟨areaIndex (2,7,9),true,(103683/1000000)⟩, ⟨areaIndex (1,2,7),true,(30089/200000)⟩, ⟨areaIndex (0,2,7),true,(150281/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 34,[432, 21, 31, 5, 8, 408, 365],⟨areaIndex (0,8,9),true,(103681/1000000)⟩⟩, .regular ⟨.polynomial 41,[423, 409, 26, 44, 419, 23, 42],⟨areaIndex (1,3,8),true,(109031/500000)⟩⟩,
   .regular ⟨.polynomial 42,[422, 410, 38, 45, 0, 14, 367],⟨areaIndex (1,7,8),true,(26893/200000)⟩⟩, .regular ⟨.polynomial 12,[17, 404, 25, 421, 46, 28, 395],⟨areaIndex (2,4,8),true,(74911/500000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 4, 417],⟨areaIndex (0,2,3),true,(381293/1000000)⟩⟩, .regular ⟨.polynomial 13,[437, 433, 8],⟨areaIndex (0,3,5),true,(340419/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 426, 419],⟨areaIndex (1,2,3),true,(67289/200000)⟩⟩, .regular ⟨.polynomial 14,[3, 415, 408],⟨areaIndex (2,4,5),true,(167911/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (1,2,5),true,(67289/200000)⟩⟩, .regular ⟨.polynomial 18,[31],⟨areaIndex (3,4,5),false,(132977/500000)⟩⟩,
   .regular ⟨.polynomial 19,[23],⟨areaIndex (2,4,5),false,(651167/1000000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,4),false,(332089/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(332089/500000)⟩, ⟨areaIndex (2,4,5),false,(651167/1000000)⟩, ⟨areaIndex (3,4,5),false,(132977/500000)⟩,
   ⟨areaIndex (1,2,5),true,(67289/200000)⟩, ⟨areaIndex (2,4,5),true,(167911/500000)⟩, ⟨areaIndex (1,2,3),true,(67289/200000)⟩,
   ⟨areaIndex (0,3,5),true,(340419/1000000)⟩, ⟨areaIndex (0,2,3),true,(381293/1000000)⟩, ⟨areaIndex (2,4,8),true,(74911/500000)⟩,
   ⟨areaIndex (1,7,8),true,(26893/200000)⟩, ⟨areaIndex (1,3,8),true,(109031/500000)⟩, ⟨areaIndex (0,8,9),true,(103681/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,1,5, false⟩,[408, 21, 438, 23, 450, 405, 401],⟨areaIndex (1,5,7),false,(778391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[409, 22, 439, 24, 31, 26, 417],⟨areaIndex (3,4,7),true,(81423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[410, 23, 440, 25, 8, 36, 20],⟨areaIndex (3,5,7),true,(232199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[411, 24, 441, 26, 447, 48, 46],⟨areaIndex (3,7,8),true,(134249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[411, 19, 444, 448, 442, 418, 17],⟨areaIndex (7,8,9),true,(98703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[411, 430, 437, 27, 43, 19, 449],⟨areaIndex (0,7,8),true,(106229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[409, 419, 22, 436, 11, 31, 40],⟨areaIndex (2,3,8),true,(193343/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[410, 420, 23, 437, 29, 429, 31],⟨areaIndex (2,7,8),true,(63333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[7, 420, 17, 24, 27, 26, 422],⟨areaIndex (3,8,9),true,(101833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[386, 6, 33, 434, 16, 26],⟨areaIndex (0,2,7),true,(150359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[387, 7, 34, 435, 15, 13],⟨areaIndex (1,2,7),true,(150471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[388, 8, 35, 436, 388],⟨areaIndex (2,5,7),false,(581801/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(581801/1000000)⟩, ⟨areaIndex (1,2,7),true,(150471/1000000)⟩, ⟨areaIndex (0,2,7),true,(150359/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(101833/1000000)⟩, ⟨areaIndex (2,7,8),true,(63333/500000)⟩, ⟨areaIndex (2,3,8),true,(193343/500000)⟩,
   ⟨areaIndex (0,7,8),true,(106229/1000000)⟩, ⟨areaIndex (7,8,9),true,(98703/1000000)⟩, ⟨areaIndex (3,7,8),true,(134249/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(232199/1000000)⟩, ⟨areaIndex (3,4,7),true,(81423/500000)⟩, ⟨areaIndex (1,5,7),false,(778391/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[389, 9, 36, 437, 12, 14],⟨areaIndex (3,4,7),false,(197201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 426, 433, 21, 466, 45, 463],⟨areaIndex (0,1,8),true,(12399/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 426, 6, 434, 39, 432, 12],⟨areaIndex (3,4,8),true,(145059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 427, 7, 435, 49, 12],⟨areaIndex (3,5,8),true,(38613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 428, 8, 436, 49, 29],⟨areaIndex (5,8,9),true,(33767/250000)⟩⟩, .regular ⟨.polynomial 20,[13, 429],⟨areaIndex (2,3,5),true,(734099/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[430, 13],⟨areaIndex (2,5,9),true,(698553/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 31, 444],⟨areaIndex (0,2,3),true,(381371/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[464, 462, 5],⟨areaIndex (0,3,4),true,(331059/1000000)⟩⟩, .regular ⟨.polynomial 24,[465, 461, 5],⟨areaIndex (0,3,5),true,(85113/250000)⟩⟩,
   .regular ⟨.polynomial 25,[462, 16, 434],⟨areaIndex (0,5,7),true,(292229/1000000)⟩⟩, .regular ⟨.polynomial 26,[463, 34, 6],⟨areaIndex (0,5,9),true,(331749/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(331749/1000000)⟩, ⟨areaIndex (0,5,7),true,(292229/1000000)⟩, ⟨areaIndex (0,3,5),true,(85113/250000)⟩,
   ⟨areaIndex (0,3,4),true,(331059/1000000)⟩, ⟨areaIndex (0,2,3),true,(381371/1000000)⟩, ⟨areaIndex (2,5,9),true,(698553/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(734099/1000000)⟩, ⟨areaIndex (5,8,9),true,(33767/250000)⟩, ⟨areaIndex (3,5,8),true,(38613/250000)⟩,
   ⟨areaIndex (3,4,8),true,(145059/1000000)⟩, ⟨areaIndex (0,1,8),true,(12399/100000)⟩, ⟨areaIndex (3,4,7),false,(197201/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 27,[13, 456, 449],⟨areaIndex (1,2,3),true,(336471/1000000)⟩⟩, .regular ⟨.polynomial 28,[450, 447, 23],⟨areaIndex (2,3,4),true,(174423/500000)⟩⟩,
   .regular ⟨.polynomial 29,[446, 18, 438],⟨areaIndex (2,5,7),true,(156333/500000)⟩⟩, .regular ⟨.polynomial 2,[7, 0, 44, 452, 404],⟨areaIndex (0,2,7),true,(75197/500000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 1, 31, 453, 405],⟨areaIndex (1,2,7),true,(150487/1000000)⟩⟩, .regular ⟨.polynomial 3,[454, 10, 453, 2, 406],⟨areaIndex (2,7,9),true,(51843/500000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 444, 42, 446, 17],⟨areaIndex (0,3,9),true,(55303/500000)⟩⟩, .regular ⟨.polynomial 6,[13, 447, 455, 449, 31],⟨areaIndex (3,5,9),true,(28953/250000)⟩⟩,
   .regular ⟨.polynomial 31,[482, 14, 10, 35, 436],⟨areaIndex (0,2,5),true,(184647/1000000)⟩⟩, .regular ⟨.polynomial 32,[36, 17, 466, 453, 410],⟨areaIndex (1,5,8),true,(29873/250000)⟩⟩,
   .regular ⟨.polynomial 8,[16, 446, 454, 31, 22],⟨areaIndex (3,5,8),true,(154461/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 475, 17, 21, 38, 479, 439],⟨areaIndex (0,2,8),true,(77571/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(77571/500000)⟩, ⟨areaIndex (3,5,8),true,(154461/1000000)⟩, ⟨areaIndex (1,5,8),true,(29873/250000)⟩,
   ⟨areaIndex (0,2,5),true,(184647/1000000)⟩, ⟨areaIndex (3,5,9),true,(28953/250000)⟩, ⟨areaIndex (0,3,9),true,(55303/500000)⟩,
   ⟨areaIndex (2,7,9),true,(51843/500000)⟩, ⟨areaIndex (1,2,7),true,(150487/1000000)⟩, ⟨areaIndex (0,2,7),true,(75197/500000)⟩,
   ⟨areaIndex (2,5,7),true,(156333/500000)⟩, ⟨areaIndex (2,3,4),true,(174423/500000)⟩, ⟨areaIndex (1,2,3),true,(336471/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 11,[13, 460, 474, 18, 12, 461, 445],⟨areaIndex (5,7,9),true,(146443/1000000)⟩⟩, .regular ⟨.polynomial 33,[451, 4, 475, 19, 6, 10, 433],⟨areaIndex (0,3,7),true,(27609/200000)⟩⟩,
   .regular ⟨.polynomial 34,[482, 19, 29, 5, 7, 458, 415],⟨areaIndex (0,8,9),true,(51849/500000)⟩⟩, .regular ⟨.polynomial 12,[14, 452, 21, 469, 42, 24, 443],⟨areaIndex (2,4,8),true,(29971/200000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 2, 465],⟨areaIndex (0,2,3),true,(381439/1000000)⟩⟩, .regular ⟨.polynomial 13,[485, 481, 6],⟨areaIndex (0,3,5),true,(340461/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 474, 467],⟨areaIndex (1,2,3),true,(336487/1000000)⟩⟩, .regular ⟨.polynomial 14,[3, 463, 456],⟨areaIndex (2,4,5),true,(67171/200000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (1,2,5),true,(336487/1000000)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,4),false,(132829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[454, 16, 484, 18, 25, 20, 462],⟨areaIndex (3,4,7),true,(162851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[455, 17, 485, 19, 5, 29, 15],⟨areaIndex (3,5,7),true,(232229/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(232229/1000000)⟩, ⟨areaIndex (3,4,7),true,(162851/1000000)⟩, ⟨areaIndex (2,3,4),false,(132829/200000)⟩,
   ⟨areaIndex (1,2,5),true,(336487/1000000)⟩, ⟨areaIndex (2,4,5),true,(67171/200000)⟩, ⟨areaIndex (1,2,3),true,(336487/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(340461/1000000)⟩, ⟨areaIndex (0,2,3),true,(381439/1000000)⟩, ⟨areaIndex (2,4,8),true,(29971/200000)⟩,
   ⟨areaIndex (0,8,9),true,(51849/500000)⟩, ⟨areaIndex (0,3,7),true,(27609/200000)⟩, ⟨areaIndex (5,7,9),true,(146443/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[456, 18, 486, 20, 492, 41, 39],⟨areaIndex (3,7,8),true,(134269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[456, 14, 489, 493, 487, 463, 12],⟨areaIndex (7,8,9),true,(19741/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[456, 475, 482, 21, 36, 14, 494],⟨areaIndex (0,7,8),true,(106233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[454, 464, 17, 481, 22, 473, 24],⟨areaIndex (2,7,8),true,(126673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[429, 4, 25, 477, 11, 19],⟨areaIndex (0,2,7),true,(18803/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[430, 5, 26, 478, 10, 8],⟨areaIndex (1,2,7),true,(150497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[431, 6, 27, 479, 431],⟨areaIndex (2,5,7),false,(581771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[0, 467, 3, 475, 37, 7],⟨areaIndex (3,5,8),true,(77237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[1, 468, 4, 476, 37, 19],⟨areaIndex (5,8,9),true,(67539/500000)⟩⟩, .regular ⟨.polynomial 20,[8, 469],⟨areaIndex (2,3,5),true,(734119/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[470, 8],⟨areaIndex (2,5,9),true,(139711/200000)⟩⟩, .regular ⟨.polynomial 40,[6, 21, 484],⟨areaIndex (0,2,3),true,(381469/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(381469/1000000)⟩, ⟨areaIndex (2,5,9),true,(139711/200000)⟩, ⟨areaIndex (2,3,5),true,(734119/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(67539/500000)⟩, ⟨areaIndex (3,5,8),true,(77237/500000)⟩, ⟨areaIndex (2,5,7),false,(581771/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(150497/1000000)⟩, ⟨areaIndex (0,2,7),true,(18803/125000)⟩, ⟨areaIndex (2,7,8),true,(126673/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(106233/1000000)⟩, ⟨areaIndex (7,8,9),true,(19741/200000)⟩, ⟨areaIndex (3,7,8),true,(134269/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 25,[500, 9, 472],⟨areaIndex (0,5,7),true,(292233/1000000)⟩⟩, .regular ⟨.polynomial 26,[501, 22, 4],⟨areaIndex (0,5,9),true,(5184/15625)⟩⟩,
   .regular ⟨.polynomial 27,[8, 494, 487],⟨areaIndex (1,2,3),true,(336497/1000000)⟩⟩, .regular ⟨.polynomial 28,[488, 485, 16],⟨areaIndex (2,3,4),true,(348851/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[484, 12, 476],⟨areaIndex (2,5,7),true,(312673/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 0, 32, 490, 442],⟨areaIndex (0,2,7),true,(150437/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 1, 21, 491, 443],⟨areaIndex (1,2,7),true,(150503/1000000)⟩⟩, .regular ⟨.polynomial 3,[492, 8, 491, 2, 444],⟨areaIndex (2,7,9),true,(103687/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 484, 492, 486, 22],⟨areaIndex (3,5,9),true,(115821/1000000)⟩⟩, .regular ⟨.polynomial 32,[24, 13, 502, 489, 446],⟨areaIndex (1,5,8),true,(29877/250000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 482, 490, 22, 15],⟨areaIndex (3,5,8),true,(154477/1000000)⟩⟩, .regular ⟨.polynomial 11,[10, 495, 509, 13, 9, 496, 480],⟨areaIndex (5,7,9),true,(9153/62500)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(9153/62500)⟩, ⟨areaIndex (3,5,8),true,(154477/1000000)⟩, ⟨areaIndex (1,5,8),true,(29877/250000)⟩,
   ⟨areaIndex (3,5,9),true,(115821/1000000)⟩, ⟨areaIndex (2,7,9),true,(103687/1000000)⟩, ⟨areaIndex (1,2,7),true,(150503/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(150437/1000000)⟩, ⟨areaIndex (2,5,7),true,(312673/1000000)⟩, ⟨areaIndex (2,3,4),true,(348851/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(336497/1000000)⟩, ⟨areaIndex (0,5,9),true,(5184/15625)⟩, ⟨areaIndex (0,5,7),true,(292233/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 13,[516, 512, 1],⟨areaIndex (0,3,5),true,(340477/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 505, 498],⟨areaIndex (1,2,3),true,(336503/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[504, 4, 487],⟨areaIndex (1,4,5),true,(76377/250000)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (1,2,5),true,(336503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[484, 8, 514, 10, 3, 18, 7],⟨areaIndex (3,5,7),true,(232241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[480, 490, 7, 507, 3, 13, 19],⟨areaIndex (2,3,8),true,(19337/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[481, 491, 8, 508, 11, 500, 13],⟨areaIndex (2,7,8),true,(31669/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[456, 2, 14, 504, 5, 3],⟨areaIndex (1,2,7),true,(150507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[457, 3, 15, 505, 457],⟨areaIndex (2,5,7),false,(581759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[0, 493, 2, 501, 23, 4],⟨areaIndex (3,5,8),true,(77241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[1, 494, 3, 502, 23, 10],⟨areaIndex (5,8,9),true,(67541/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(67541/500000)⟩, ⟨areaIndex (3,5,8),true,(77241/500000)⟩, ⟨areaIndex (2,5,7),false,(581759/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(150507/1000000)⟩, ⟨areaIndex (2,7,8),true,(31669/250000)⟩, ⟨areaIndex (2,3,8),true,(19337/50000)⟩,
   ⟨areaIndex (3,5,7),true,(232241/1000000)⟩, ⟨areaIndex (1,2,5),true,(336503/1000000)⟩, ⟨areaIndex (1,4,5),true,(76377/250000)⟩,
   ⟨areaIndex (1,2,3),true,(336503/1000000)⟩, ⟨areaIndex (0,3,5),true,(340477/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(292233/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(336503/1000000)⟩, ⟨areaIndex (1,2,7),true,(150507/1000000)⟩, ⟨areaIndex (1,4,5),true,(76377/250000)⟩,
   ⟨areaIndex (2,3,4),true,(348851/1000000)⟩, ⟨areaIndex (2,3,8),true,(19337/50000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(312673/1000000)⟩, ⟨areaIndex (2,5,9),true,(139711/200000)⟩, ⟨areaIndex (3,5,8),true,(77241/500000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(67541/500000)⟩]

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
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpppStage1
