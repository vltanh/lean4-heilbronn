module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmmmpmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmpmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((135313/1000000),(239669/1000000)), ((136687/1000000),(295897/1000000)), ((120387/200000),(32371/40000)), ((215449/500000),(616471/1000000)), ((136687/1000000),(431469/1000000)), ((81407/125000),(79473/100000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((515063/1000000),(358177/500000)), ((75343/200000),(500321/1000000)), ((229687/1000000),(96351/200000)), ((318211/500000),(893457/1000000)), ((905219/1000000),(1)), ((169211/1000000),(398287/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,8) false, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,3,8) true, Bracket.fact (0,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(310416285117/1000000000000)⟩, ⟨areaIndex (4,5,7),false,(73656018021/200000000000)⟩, ⟨areaIndex (3,4,5),false,(221910822951/500000000000)⟩,
   ⟨areaIndex (2,4,9),false,(18230225943/31250000000)⟩, ⟨areaIndex (2,3,4),false,(21402403119/31250000000)⟩, ⟨areaIndex (1,5,9),false,(740541395659/1000000000000)⟩,
   ⟨areaIndex (1,5,7),false,(529066131437/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(863313/1000000)⟩, ⟨areaIndex (1,3,4),false,(863313/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(659417/1000000)⟩, ⟨areaIndex (0,4,9),false,(430026792037/500000000000)⟩, ⟨areaIndex (0,3,5),false,(659417/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(164856874621/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(9458515591/20000000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(136687/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(293026364437/500000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(211993234981/1000000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(55831021613/200000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(411587/1000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(12529438279/40000000000)⟩, ⟨areaIndex (0,1,9),true,(127121314473/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(102691234893/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(136687/1000000)⟩, ⟨areaIndex (0,1,3),true,(35143125379/200000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,7,9) true false
      [((1),[8, 13]), ((-1),[8]), ((-1),[4, 13]), ((-1),[9, 12]), ((1),[4, 9]), ((1),[12])] (310416285117/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (73656018021/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (221910822951/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (18230225943/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (21402403119/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (740541395659/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (529066131437/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (863313/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (863313/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (659417/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (430026792037/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (659417/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (164856874621/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (9458515591/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (136687/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (293026364437/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (211993234981/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (55831021613/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (411587/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (12529438279/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (127121314473/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (102691234893/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (136687/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (35143125379/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 1 4 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 2 4 5 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 3 4 5 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 4 0 3 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 4 3 5 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 3 4 0 5 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 5 0 4 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 5 1 4 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 3 7 0 1 4 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 4 8 0 3 5 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 4 8 1 3 5 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 9 0 1 3 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 8 0 3 4 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 1 3 4 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,4,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,4,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,4,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((-1),[(4,5,7),(1,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(1,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[(3,4,5),(4,5,7)]), ((-1023/1000),[(3,4,5)]), ((1023/1000),[(3,4,7)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,3,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,3,4) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,4,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,8,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (4,5,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨4,0,1,3,7⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨7,1,4,8,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨7,3,4,8,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨8,1,4,7,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨9,3,4,7,8⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 1 3 4 5 7 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 4 8 0 1 3 5

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 7 8 0 1 4 5

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 7 9 1 3 4 5

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 7 9 3 4 5 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 8 9 0 1 3 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 8 9 1 3 4 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,3,4,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 21, 18],⟨areaIndex (3,4,8),false,(128911/500000)⟩⟩, .regular ⟨.polynomial 1,[43, 38, 42, 40, 13],⟨areaIndex (0,7,9),true,(27449/250000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 25, 46, 30, 6],⟨areaIndex (0,3,9),true,(136773/1000000)⟩⟩, .regular ⟨.polynomial 3,[47, 25, 45, 27, 14],⟨areaIndex (3,4,7),true,(5489/40000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 20, 42, 0, 3],⟨areaIndex (0,4,7),true,(149917/500000)⟩⟩, .regular ⟨.polynomial 5,[39, 21, 36, 1, 4],⟨areaIndex (1,4,7),true,(149917/500000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 24, 46, 27, 8],⟨areaIndex (0,5,8),true,(26433/250000)⟩⟩, .regular ⟨.polynomial 7,[36, 25, 34, 28, 9],⟨areaIndex (2,5,8),true,(157561/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 22, 6, 25, 17],⟨areaIndex (4,7,9),true,(36083/250000)⟩⟩, .regular ⟨.polynomial 9,[44, 32, 39, 37, 12],⟨areaIndex (1,3,9),true,(62731/500000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 24, 30, 27, 10],⟨areaIndex (3,5,9),true,(2229/20000)⟩⟩, .regular ⟨.polynomial 11,[5, 8, 2, 61, 41, 53, 23],⟨areaIndex (1,7,9),true,(158819/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(158819/1000000)⟩, ⟨areaIndex (3,5,9),true,(2229/20000)⟩, ⟨areaIndex (1,3,9),true,(62731/500000)⟩,
   ⟨areaIndex (4,7,9),true,(36083/250000)⟩, ⟨areaIndex (2,5,8),true,(157561/1000000)⟩, ⟨areaIndex (0,5,8),true,(26433/250000)⟩,
   ⟨areaIndex (1,4,7),true,(149917/500000)⟩, ⟨areaIndex (0,4,7),true,(149917/500000)⟩, ⟨areaIndex (3,4,7),true,(5489/40000)⟩,
   ⟨areaIndex (0,3,9),true,(136773/1000000)⟩, ⟨areaIndex (0,7,9),true,(27449/250000)⟩, ⟨areaIndex (3,4,8),false,(128911/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[39, 54, 31, 57, 38, 55, 24],⟨areaIndex (2,5,7),true,(91969/500000)⟩⟩, .regular ⟨.polynomial 13,[32, 10, 27, 57, 30, 55, 24],⟨areaIndex (4,7,9),true,(97547/500000)⟩⟩,
   .regular ⟨.polynomial 13,[33, 11, 28, 58, 31, 56, 14],⟨areaIndex (0,3,5),true,(414439/1000000)⟩⟩, .regular ⟨.polynomial 14,[57, 45, 35, 64, 12, 9, 23],⟨areaIndex (0,7,9),true,(136987/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[30, 50, 36, 48, 5, 10, 23],⟨areaIndex (3,5,7),true,(2003/15625)⟩⟩, .regular ⟨.polynomial 16,[53, 40, 31, 61, 1, 41, 26],⟨areaIndex (3,4,7),true,(92867/500000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 39, 34, 3, 56, 1, 20],⟨areaIndex (0,7,8),true,(176533/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 40, 35, 52, 50, 2, 21],⟨areaIndex (1,7,8),true,(212493/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[69, 40, 50, 62, 66, 2, 30],⟨areaIndex (1,3,7),true,(117277/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 37, 4, 59, 63, 39, 20],⟨areaIndex (0,5,7),true,(1433/6250)⟩⟩,
   .regular ⟨.polynomial 21,[55, 38, 5, 53, 1, 40, 21],⟨areaIndex (1,5,7),true,(299941/1000000)⟩⟩, .regular ⟨.polynomial 21,[56, 39, 6, 54, 2, 41, 29],⟨areaIndex (3,4,8),true,(73083/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(73083/500000)⟩, ⟨areaIndex (1,5,7),true,(299941/1000000)⟩, ⟨areaIndex (0,5,7),true,(1433/6250)⟩,
   ⟨areaIndex (1,3,7),true,(117277/1000000)⟩, ⟨areaIndex (1,7,8),true,(212493/1000000)⟩, ⟨areaIndex (0,7,8),true,(176533/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(92867/500000)⟩, ⟨areaIndex (3,5,7),true,(2003/15625)⟩, ⟨areaIndex (0,7,9),true,(136987/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(414439/1000000)⟩, ⟨areaIndex (4,7,9),true,(97547/500000)⟩, ⟨areaIndex (2,5,7),true,(91969/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[74, 10, 66, 54, 71, 47, 34],⟨areaIndex (1,3,7),true,(126007/1000000)⟩⟩, .regular ⟨.polynomial 23,[48, 18, 62, 46, 22, 43, 37],⟨areaIndex (5,8,9),true,(105661/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[60, 39, 49, 6, 16, 42, 33],⟨areaIndex (3,7,8),true,(55583/500000)⟩⟩, .regular ⟨.polynomial 25,[65, 8, 43],⟨areaIndex (0,4,7),true,(362533/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[0, 12, 14],⟨areaIndex (0,4,9),true,(347307/500000)⟩⟩, .regular ⟨.polynomial 27,[4, 9, 2],⟨areaIndex (1,3,8),true,(224833/500000)⟩⟩,
   .regular ⟨.polynomial 28,[61, 10, 46],⟨areaIndex (1,4,7),true,(398493/1000000)⟩⟩, .regular ⟨.polynomial 29,[38, 19, 17],⟨areaIndex (1,4,7),false,(2547/5000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 39, 18],⟨areaIndex (1,7,9),false,(134863/500000)⟩⟩, .regular ⟨.polynomial 29,[2, 21, 19],⟨areaIndex (1,4,9),true,(376203/500000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 22, 47],⟨areaIndex (1,8,9),true,(58039/125000)⟩⟩, .regular ⟨.polynomial 31,[60, 27, 53],⟨areaIndex (2,4,5),true,(343561/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(343561/1000000)⟩, ⟨areaIndex (1,8,9),true,(58039/125000)⟩, ⟨areaIndex (1,4,9),true,(376203/500000)⟩,
   ⟨areaIndex (1,7,9),false,(134863/500000)⟩, ⟨areaIndex (1,4,7),false,(2547/5000)⟩, ⟨areaIndex (1,4,7),true,(398493/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(224833/500000)⟩, ⟨areaIndex (0,4,9),true,(347307/500000)⟩, ⟨areaIndex (0,4,7),true,(362533/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(55583/500000)⟩, ⟨areaIndex (5,8,9),true,(105661/1000000)⟩, ⟨areaIndex (1,3,7),true,(126007/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 32,[12, 57, 54],⟨areaIndex (3,4,5),true,(166083/500000)⟩⟩, .support 33 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [56, 5] ⟨areaIndex (1,4,5),true,(17509/125000)⟩,
   .support 34 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [57, 40] ⟨areaIndex (3,5,7),true,(157957/1000000)⟩, .support 35 ⟨areaIndex (3,4,5), areaIndex (4,5,7), areaIndex (3,4,7), (1023/1000)⟩ [2, 40] ⟨areaIndex (3,4,7),true,(106293/500000)⟩,
   .regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,5),false,(333917/500000)⟩⟩, .regular ⟨.polynomial 37,[5],⟨areaIndex (2,3,4),false,(656439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[54, 2, 14, 84, 39, 13],⟨areaIndex (0,7,9),true,(34631/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[55, 3, 15, 85, 89, 33, 9],⟨areaIndex (1,7,9),true,(12289/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[55, 5, 22, 86, 56, 84],⟨areaIndex (0,4,7),false,(497467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,4, false⟩,[56, 6, 23, 87, 94, 53, 7],⟨areaIndex (1,4,7),false,(241131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[57, 7, 24, 88, 91, 75],⟨areaIndex (2,3,7),true,(141731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[2, 63, 28, 85, 44, 70, 67],⟨areaIndex (3,8,9),true,(101183/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(101183/1000000)⟩, ⟨areaIndex (2,3,7),true,(141731/1000000)⟩, ⟨areaIndex (1,4,7),false,(241131/500000)⟩,
   ⟨areaIndex (0,4,7),false,(497467/1000000)⟩, ⟨areaIndex (1,7,9),true,(12289/62500)⟩, ⟨areaIndex (0,7,9),true,(34631/250000)⟩,
   ⟨areaIndex (2,3,4),false,(656439/1000000)⟩, ⟨areaIndex (2,3,5),false,(333917/500000)⟩, ⟨areaIndex (3,4,7),true,(106293/500000)⟩,
   ⟨areaIndex (3,5,7),true,(157957/1000000)⟩, ⟨areaIndex (1,4,5),true,(17509/125000)⟩, ⟨areaIndex (3,4,5),true,(166083/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[57, 62, 5, 26, 92, 11, 71],⟨areaIndex (3,4,7),true,(114001/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, true⟩,[57, 0, 18, 24, 99, 61],⟨areaIndex (0,3,7),false,(89853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[58, 1, 19, 25, 58],⟨areaIndex (3,4,7),false,(338813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,3, true⟩,[5, 67, 31, 82, 101, 63, 1],⟨areaIndex (0,3,8),false,(253571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,9, true⟩,[6, 68, 32, 83, 59, 19],⟨areaIndex (1,8,9),false,(582363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[7, 69, 33, 84, 87, 4],⟨areaIndex (3,4,8),true,(889/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[8, 70, 34, 85, 20, 40],⟨areaIndex (4,8,9),true,(182717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,4,9, false⟩,[62, 41, 11, 24, 62],⟨areaIndex (4,7,9),false,(67049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[63, 1, 21, 87, 102, 66],⟨areaIndex (0,8,9),false,(558473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[62, 71, 13, 34, 91, 20, 80],⟨areaIndex (3,4,7),true,(231977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[63, 72, 14, 35, 28, 79, 10],⟨areaIndex (3,7,8),true,(28221/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[18, 20, 46, 12, 110, 109, 107],⟨areaIndex (0,1,7),true,(115781/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(115781/1000000)⟩, ⟨areaIndex (3,7,8),true,(28221/200000)⟩, ⟨areaIndex (3,4,7),true,(231977/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(558473/1000000)⟩, ⟨areaIndex (4,7,9),false,(67049/250000)⟩, ⟨areaIndex (4,8,9),true,(182717/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(889/5000)⟩, ⟨areaIndex (1,8,9),false,(582363/1000000)⟩, ⟨areaIndex (0,3,8),false,(253571/500000)⟩,
   ⟨areaIndex (3,4,7),false,(338813/1000000)⟩, ⟨areaIndex (0,3,7),false,(89853/500000)⟩, ⟨areaIndex (3,4,7),true,(114001/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[62, 78, 81, 6, 110, 109, 108],⟨areaIndex (0,1,8),true,(59743/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[63, 79, 82, 7, 81, 47, 75],⟨areaIndex (7,8,9),true,(114393/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 78],⟨areaIndex (0,3,4),true,(148191/200000)⟩⟩, .regular ⟨.polynomial 39,[11, 105, 4],⟨areaIndex (0,7,8),false,(273037/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[39, 33, 6],⟨areaIndex (1,3,4),true,(756477/1000000)⟩⟩, .regular ⟨.polynomial 41,[40, 45, 6],⟨areaIndex (1,3,8),true,(95921/200000)⟩⟩,
   .regular ⟨.polynomial 42,[35, 22, 52],⟨areaIndex (1,4,9),true,(790211/1000000)⟩⟩, .regular ⟨.polynomial 43,[47, 23, 5],⟨areaIndex (1,8,9),true,(52351/100000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 24, 6],⟨areaIndex (1,7,8),false,(135673/500000)⟩⟩, .regular ⟨.polynomial 43,[16, 49, 7],⟨areaIndex (1,7,9),false,(255477/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[88, 15, 44],⟨areaIndex (4,5,9),true,(190689/500000)⟩⟩, .regular ⟨.polynomial 45,[121, 12, 113, 5, 19],⟨areaIndex (1,3,7),true,(3421/25000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(3421/25000)⟩, ⟨areaIndex (4,5,9),true,(190689/500000)⟩, ⟨areaIndex (1,7,9),false,(255477/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(135673/500000)⟩, ⟨areaIndex (1,8,9),true,(52351/100000)⟩, ⟨areaIndex (1,4,9),true,(790211/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(95921/200000)⟩, ⟨areaIndex (1,3,4),true,(756477/1000000)⟩, ⟨areaIndex (0,7,8),false,(273037/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(148191/200000)⟩, ⟨areaIndex (7,8,9),true,(114393/1000000)⟩, ⟨areaIndex (0,1,8),true,(59743/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 2,[117, 95, 9, 100, 30],⟨areaIndex (0,3,9),true,(2987/20000)⟩⟩, .regular ⟨.polynomial 46,[10, 14, 115, 19, 21],⟨areaIndex (3,4,7),true,(47753/200000)⟩⟩,
   .regular ⟨.polynomial 47,[123, 0, 11, 43, 82],⟨areaIndex (0,4,7),true,(379817/1000000)⟩⟩, .regular ⟨.polynomial 48,[117, 61, 0, 95, 24],⟨areaIndex (0,7,9),true,(31561/200000)⟩⟩,
   .regular ⟨.polynomial 49,[1, 14, 0, 92, 20],⟨areaIndex (0,7,8),true,(216723/1000000)⟩⟩, .regular ⟨.polynomial 49,[2, 15, 1, 93, 13],⟨areaIndex (4,7,9),true,(2661/12500)⟩⟩,
   .regular ⟨.polynomial 50,[6, 0, 47, 98, 8],⟨areaIndex (3,4,7),true,(51817/200000)⟩⟩, .regular ⟨.polynomial 51,[48, 17, 35, 95, 10],⟨areaIndex (4,7,9),true,(47077/200000)⟩⟩,
   .regular ⟨.polynomial 52,[1, 94, 100, 99, 24],⟨areaIndex (3,5,7),true,(186587/1000000)⟩⟩, .regular ⟨.polynomial 53,[2, 19, 101, 97, 25],⟨areaIndex (3,7,8),true,(28551/200000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 98, 5, 113, 13],⟨areaIndex (0,4,8),true,(11523/100000)⟩⟩, .regular ⟨.polynomial 55,[17, 99, 114, 1, 14],⟨areaIndex (3,4,8),true,(42661/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(42661/200000)⟩, ⟨areaIndex (0,4,8),true,(11523/100000)⟩, ⟨areaIndex (3,7,8),true,(28551/200000)⟩,
   ⟨areaIndex (3,5,7),true,(186587/1000000)⟩, ⟨areaIndex (4,7,9),true,(47077/200000)⟩, ⟨areaIndex (3,4,7),true,(51817/200000)⟩,
   ⟨areaIndex (4,7,9),true,(2661/12500)⟩, ⟨areaIndex (0,7,8),true,(216723/1000000)⟩, ⟨areaIndex (0,7,9),true,(31561/200000)⟩,
   ⟨areaIndex (0,4,7),true,(379817/1000000)⟩, ⟨areaIndex (3,4,7),true,(47753/200000)⟩, ⟨areaIndex (0,3,9),true,(2987/20000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[115, 22, 16, 100, 15],⟨areaIndex (4,8,9),true,(27329/125000)⟩⟩, .regular ⟨.polynomial 9,[120, 108, 18, 113, 88],⟨areaIndex (1,3,9),true,(88/625)⟩⟩,
   .regular ⟨.polynomial 57,[109, 24, 106, 1, 30],⟨areaIndex (3,8,9),true,(2887/25000)⟩⟩, .regular ⟨.polynomial 11,[56, 14, 7, 137, 20, 129, 99],⟨areaIndex (1,7,9),true,(42307/200000)⟩⟩,
   .regular ⟨.polynomial 13,[107, 15, 102, 25, 17, 130, 32],⟨areaIndex (0,3,5),true,(136137/250000)⟩⟩, .regular ⟨.polynomial 58,[108, 3, 103, 24, 18, 17, 33],⟨areaIndex (1,3,5),true,(603377/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 111, 106, 1, 7, 9, 92],⟨areaIndex (0,7,8),true,(121069/500000)⟩⟩, .regular ⟨.polynomial 18,[22, 93, 60, 112, 122, 10, 107],⟨areaIndex (1,3,5),false,(354929/500000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 113, 108, 2, 123, 11, 94],⟨areaIndex (1,7,8),true,(249033/1000000)⟩⟩, .regular ⟨.polynomial 18,[62, 114, 109, 3, 124, 12, 24],⟨areaIndex (3,4,5),true,(203663/500000)⟩⟩,
   .regular ⟨.polynomial 59,[144, 112, 5, 125, 142, 10, 2],⟨areaIndex (0,4,8),true,(30577/250000)⟩⟩, .regular ⟨.polynomial 60,[144, 110, 135, 2, 143, 111, 31],⟨areaIndex (1,4,5),true,(81529/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(81529/500000)⟩, ⟨areaIndex (0,4,8),true,(30577/250000)⟩, ⟨areaIndex (3,4,5),true,(203663/500000)⟩,
   ⟨areaIndex (1,7,8),true,(249033/1000000)⟩, ⟨areaIndex (1,3,5),false,(354929/500000)⟩, ⟨areaIndex (0,7,8),true,(121069/500000)⟩,
   ⟨areaIndex (1,3,5),true,(603377/1000000)⟩, ⟨areaIndex (0,3,5),true,(136137/250000)⟩, ⟨areaIndex (1,7,9),true,(42307/200000)⟩,
   ⟨areaIndex (3,8,9),true,(2887/25000)⟩, ⟨areaIndex (1,3,9),true,(88/625)⟩, ⟨areaIndex (4,8,9),true,(27329/125000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 61,[31, 110, 2, 8, 0, 116, 4],⟨areaIndex (4,7,9),true,(241851/1000000)⟩⟩, .regular ⟨.polynomial 62,[115, 117, 118, 0, 13, 111, 99],⟨areaIndex (7,8,9),true,(57431/500000)⟩⟩,
   .regular ⟨.polynomial 63,[148, 0, 140, 30, 38, 11, 41],⟨areaIndex (1,3,7),true,(73629/500000)⟩⟩, .regular ⟨.polynomial 64,[34, 1, 68, 12, 0, 14, 46],⟨areaIndex (3,4,7),true,(141753/500000)⟩⟩,
   .regular ⟨.polynomial 65,[112, 142, 0],⟨areaIndex (0,4,7),false,(447779/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 10, 117],⟨areaIndex (0,4,7),true,(228723/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(228723/500000)⟩, ⟨areaIndex (0,4,7),false,(447779/1000000)⟩, ⟨areaIndex (3,4,7),true,(141753/500000)⟩,
   ⟨areaIndex (1,3,7),true,(73629/500000)⟩, ⟨areaIndex (7,8,9),true,(57431/500000)⟩, ⟨areaIndex (4,7,9),true,(241851/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,4,7)) (low := (228723/500000))
    (high := (447779/1000000)) hb9
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmpmmpStage1
