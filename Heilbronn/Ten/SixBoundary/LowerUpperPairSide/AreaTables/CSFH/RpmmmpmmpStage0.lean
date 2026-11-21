module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rpmmmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((30509/250000),(285053/1000000)), ((106177/1000000),(375891/1000000)), ((127039/250000),(867503/1000000)), ((416189/1000000),(821691/1000000)), ((106177/1000000),(569451/1000000)), ((63201/125000),(498559/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((428043/1000000),(226703/250000)), ((85199/250000),(92963/125000)), ((199177/1000000),(612731/1000000)), ((543731/1000000),(907/1000)), ((800177/1000000),(1)), ((24417/200000),(317451/500000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(545311738969/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(373530635529/500000000000)⟩, ⟨areaIndex (2,3,4),false,(822146526489/1000000000000)⟩,
   ⟨areaIndex (1,4,9),false,(893823/1000000)⟩, ⟨areaIndex (1,3,4),false,(893823/1000000)⟩, ⟨areaIndex (1,2,4),false,(380663/500000)⟩,
   ⟨areaIndex (0,5,9),false,(437541/500000)⟩, ⟨areaIndex (0,4,9),false,(877958797327/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(437541/500000)⟩,
   ⟨areaIndex (0,3,4),false,(846731716919/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(428036749243/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(471996202671/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(18881404773/200000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,7),true,(150341081187/1000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(393570680113/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(67877902967/250000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(106177/1000000)⟩, ⟨areaIndex (0,1,3),true,(153268283081/1000000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (545311738969/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (373530635529/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (822146526489/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (893823/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (893823/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (380663/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (437541/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (877958797327/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (437541/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (846731716919/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (428036749243/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (471996202671/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (18881404773/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (150341081187/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (393570680113/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (67877902967/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (106177/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (153268283081/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 3 2 4 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 4 5 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 4 2 3 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 4 3 5 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 0 3 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 0 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 0 4 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 3 5 1 2 4 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 3 5 1 4 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 4 9 0 1 3 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 7 0 3 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 8 0 3 4 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 1 3 4 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 8 9 0 2 3 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 8 9 0 3 4 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,5,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,3,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,4,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,3,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,4,5,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,4,5,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (4,5,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def terms37 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .fan (0,3,4) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,2,4) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,3,8) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,4,5) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,8,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (3,4,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 0 3 1 4 5 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 0 3 4 7 8 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 1 4 0 2 3 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 3 5 0 2 4 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,2,4,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (1,3,5,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,4,7,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,7,8,9)

def clause66 : Clause := [(relation66.index facts false).getD []]

def terms67 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms68 : SignedPoly := [((-1),[(4,5,7),(1,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(1,4,5)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation69 : Relation := .fan (0,2,4) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (2,3,4) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 5 8 0 2 3 4

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .fan (0,4,7) 8

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .fan (2,4,9) 7

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 2 4 0 3 7 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (1,4,9) 7

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 3 7 0 2 4 9

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (2,3,5,7)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (0,5,7,9)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (0,4,9) 7

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .fan (4,5,9) 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (0,4,7,9)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (1,3,4,7)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (2,5,7,9)

def clause88 : Clause := [(relation88.index facts true).getD []]

def terms89 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause89 : Clause := [(terms89.index facts).getD []]

theorem clause89_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause89).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms89 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms89,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   clause37_holds S hbox hs,
   clause38_holds S hbox hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   clause67_holds S hs,
   clause68_holds S hs,
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   clause89_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[48, 43, 21],⟨areaIndex (0,3,5),true,(280407/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 46, 13],⟨areaIndex (0,8,9),false,(691959/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 43, 13],⟨areaIndex (0,5,9),true,(280407/1000000)⟩⟩, .regular ⟨.polynomial 3,[60, 36, 58, 42, 8],⟨areaIndex (0,1,9),true,(19549/200000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 40, 43, 42, 7],⟨areaIndex (1,2,3),true,(50619/500000)⟩⟩, .regular ⟨.polynomial 5,[57, 27, 54, 34, 7],⟨areaIndex (0,3,9),true,(109217/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 32, 40, 38, 11],⟨areaIndex (3,4,8),true,(118857/1000000)⟩⟩, .regular ⟨.polynomial 7,[41, 32, 40, 33, 12],⟨areaIndex (4,8,9),true,(118857/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 33, 52, 47, 11],⟨areaIndex (0,2,9),true,(102719/1000000)⟩⟩, .regular ⟨.polynomial 9,[48, 31, 42, 38, 10],⟨areaIndex (1,3,9),true,(97971/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 58, 26, 62, 37, 9, 19],⟨areaIndex (2,5,7),true,(30181/200000)⟩⟩, .regular ⟨.polynomial 11,[27, 5, 22, 60, 25, 59, 19],⟨areaIndex (4,7,9),true,(138227/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(138227/1000000)⟩, ⟨areaIndex (2,5,7),true,(30181/200000)⟩, ⟨areaIndex (1,3,9),true,(97971/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(102719/1000000)⟩, ⟨areaIndex (4,8,9),true,(118857/1000000)⟩, ⟨areaIndex (3,4,8),true,(118857/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(109217/1000000)⟩, ⟨areaIndex (1,2,3),true,(50619/500000)⟩, ⟨areaIndex (0,1,9),true,(19549/200000)⟩,
   ⟨areaIndex (0,5,9),true,(280407/1000000)⟩, ⟨areaIndex (0,8,9),false,(691959/1000000)⟩, ⟨areaIndex (0,3,5),true,(280407/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 57, 32, 63, 42, 59, 21],⟨areaIndex (2,5,8),true,(30221/250000)⟩⟩, .regular ⟨.polynomial 13,[24, 62, 31, 60, 32, 59, 20],⟨areaIndex (3,5,7),true,(56459/500000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 47, 32, 69, 8, 49, 18],⟨areaIndex (0,7,9),true,(117347/1000000)⟩⟩, .regular ⟨.polynomial 15,[26, 66, 0, 43, 12, 42, 16],⟨areaIndex (0,5,7),true,(63863/500000)⟩⟩,
   .regular ⟨.polynomial 16,[62, 36, 29, 15, 61, 2, 16],⟨areaIndex (0,7,8),true,(114661/1000000)⟩⟩, .regular ⟨.polynomial 17,[57, 37, 43, 54, 51, 48, 17],⟨areaIndex (1,2,8),true,(201077/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[53, 38, 31, 55, 52, 4, 18],⟨areaIndex (1,7,8),true,(29467/200000)⟩⟩, .regular ⟨.polynomial 19,[75, 7, 67, 52, 72, 41, 26],⟨areaIndex (1,3,7),true,(21499/200000)⟩⟩,
   .regular ⟨.polynomial 20,[69, 31, 42, 4, 14, 36, 27],⟨areaIndex (3,5,7),true,(487/4000)⟩⟩, .regular ⟨.polynomial 21,[43, 63, 65, 41, 15, 36, 30],⟨areaIndex (5,8,9),true,(19687/200000)⟩⟩,
   .regular ⟨.polynomial 22,[60, 32, 44, 3, 12, 35, 25],⟨areaIndex (3,7,8),true,(24433/250000)⟩⟩, .regular ⟨.polynomial 23,[75, 33, 71, 46, 73, 40, 21],⟨areaIndex (2,3,7),true,(18839/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(18839/200000)⟩, ⟨areaIndex (3,7,8),true,(24433/250000)⟩, ⟨areaIndex (5,8,9),true,(19687/200000)⟩,
   ⟨areaIndex (3,5,7),true,(487/4000)⟩, ⟨areaIndex (1,3,7),true,(21499/200000)⟩, ⟨areaIndex (1,7,8),true,(29467/200000)⟩,
   ⟨areaIndex (1,2,8),true,(201077/1000000)⟩, ⟨areaIndex (0,7,8),true,(114661/1000000)⟩, ⟨areaIndex (0,5,7),true,(63863/500000)⟩,
   ⟨areaIndex (0,7,9),true,(117347/1000000)⟩, ⟨areaIndex (3,5,7),true,(56459/500000)⟩, ⟨areaIndex (2,5,8),true,(30221/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[73, 34, 70, 41, 72, 16, 22],⟨areaIndex (3,4,7),true,(73373/500000)⟩⟩, .regular ⟨.polynomial 25,[34, 73, 0],⟨areaIndex (0,4,7),false,(303493/500000)⟩⟩,
   .regular ⟨.polynomial 26,[74, 10, 5],⟨areaIndex (0,3,5),true,(85619/250000)⟩⟩, .regular ⟨.polynomial 27,[75, 10, 4],⟨areaIndex (0,3,8),true,(305393/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[73, 11, 41],⟨areaIndex (0,4,7),true,(300661/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 14, 39],⟨areaIndex (0,8,9),true,(20313/62500)⟩⟩,
   .regular ⟨.polynomial 30,[12, 64, 56],⟨areaIndex (1,2,4),true,(387077/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 12, 8],⟨areaIndex (1,3,8),true,(176281/500000)⟩⟩,
   .regular ⟨.polynomial 32,[66, 13, 45],⟨areaIndex (1,4,7),true,(66667/200000)⟩⟩, .regular ⟨.polynomial 33,[9, 57, 10],⟨areaIndex (2,3,8),true,(284927/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[60, 21, 49],⟨areaIndex (2,4,5),true,(76721/250000)⟩⟩, .regular ⟨.polynomial 35,[28, 55, 50],⟨areaIndex (3,4,5),true,(304857/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(304857/1000000)⟩, ⟨areaIndex (2,4,5),true,(76721/250000)⟩, ⟨areaIndex (2,3,8),true,(284927/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(66667/200000)⟩, ⟨areaIndex (1,3,8),true,(176281/500000)⟩, ⟨areaIndex (1,2,4),true,(387077/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(20313/62500)⟩, ⟨areaIndex (0,4,7),true,(300661/1000000)⟩, ⟨areaIndex (0,3,8),true,(305393/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(85619/250000)⟩, ⟨areaIndex (0,4,7),false,(303493/500000)⟩, ⟨areaIndex (3,4,7),true,(73373/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[51, 28, 14],⟨areaIndex (4,5,9),true,(77573/250000)⟩⟩, .regular ⟨.polynomial 37,[86],⟨areaIndex (0,1,3),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 38,[1],⟨areaIndex (2,5,9),false,(172427/250000)⟩⟩, .support 39 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [55, 39] ⟨areaIndex (3,5,7),true,(65139/500000)⟩,
   .regular ⟨.polynomial 40,[4],⟨areaIndex (2,3,5),false,(695143/1000000)⟩⟩, .regular ⟨.polynomial 41,[6],⟨areaIndex (2,3,4),false,(173279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,5, true⟩,[51, 17, 13, 90, 15, 89],⟨areaIndex (0,5,7),true,(65911/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[52, 18, 14, 91, 39, 33, 76],⟨areaIndex (1,7,9),true,(81657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,4, false⟩,[18, 57, 27, 89, 93, 19],⟨areaIndex (3,4,8),true,(25763/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[19, 58, 28, 90, 39, 67, 63],⟨areaIndex (3,8,9),true,(23871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[20, 59, 29, 91, 90, 34],⟨areaIndex (4,8,9),true,(12751/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[54, 0, 17, 92, 104, 16, 86],⟨areaIndex (1,2,8),true,(201863/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(201863/1000000)⟩, ⟨areaIndex (4,8,9),true,(12751/100000)⟩, ⟨areaIndex (3,8,9),true,(23871/250000)⟩,
   ⟨areaIndex (3,4,8),true,(25763/200000)⟩, ⟨areaIndex (1,7,9),true,(81657/500000)⟩, ⟨areaIndex (0,5,7),true,(65911/500000)⟩,
   ⟨areaIndex (2,3,4),false,(173279/250000)⟩, ⟨areaIndex (2,3,5),false,(695143/1000000)⟩, ⟨areaIndex (3,5,7),true,(65139/500000)⟩,
   ⟨areaIndex (2,5,9),false,(172427/250000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(77573/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[54, 59, 33, 5, 97, 12, 70],⟨areaIndex (3,4,7),true,(185281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[55, 60, 34, 6, 21, 69, 3],⟨areaIndex (3,7,8),true,(57973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,3, true⟩,[55, 76, 84, 2, 106, 102, 59],⟨areaIndex (0,3,8),false,(293989/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[56, 77, 85, 3, 47, 42, 58],⟨areaIndex (0,8,9),false,(638977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[57, 78, 86, 4, 47, 56],⟨areaIndex (1,3,8),false,(331543/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[58, 79, 87, 5, 92, 56],⟨areaIndex (1,8,9),false,(664093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[58, 5, 21, 34, 108, 27, 101],⟨areaIndex (0,5,7),true,(186037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[59, 6, 22, 35, 59],⟨areaIndex (1,4,7),false,(601047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[60, 11, 90, 24, 110, 29, 103],⟨areaIndex (0,5,8),true,(118957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 7, 38, 37, 96, 86, 80],⟨areaIndex (2,7,9),true,(123153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[2, 71, 39, 92, 96, 9],⟨areaIndex (3,4,8),true,(136051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[5, 69, 15, 40, 97, 0, 81],⟨areaIndex (3,4,7),true,(187751/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(187751/1000000)⟩, ⟨areaIndex (3,4,8),true,(136051/1000000)⟩, ⟨areaIndex (2,7,9),true,(123153/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(118957/1000000)⟩, ⟨areaIndex (1,4,7),false,(601047/1000000)⟩, ⟨areaIndex (0,5,7),true,(186037/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(664093/1000000)⟩, ⟨areaIndex (1,3,8),false,(331543/500000)⟩, ⟨areaIndex (0,8,9),false,(638977/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(293989/500000)⟩, ⟨areaIndex (3,7,8),true,(57973/500000)⟩, ⟨areaIndex (3,4,7),true,(185281/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 20, 49, 36, 117, 116, 114],⟨areaIndex (0,1,7),true,(106083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[22, 72, 3, 50, 27, 81, 15],⟨areaIndex (3,7,8),true,(59711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[62, 77, 82, 3, 93, 27],⟨areaIndex (2,5,8),true,(15667/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[63, 78, 83, 4, 81, 51, 74],⟨areaIndex (7,8,9),true,(100713/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 77],⟨areaIndex (0,3,4),true,(89909/125000)⟩⟩, .regular ⟨.polynomial 43,[78, 1],⟨areaIndex (0,4,9),true,(700563/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 79],⟨areaIndex (1,3,4),true,(89909/125000)⟩⟩, .regular ⟨.polynomial 45,[80, 3],⟨areaIndex (1,4,9),true,(700563/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[77, 116, 8],⟨areaIndex (0,4,7),false,(565981/1000000)⟩⟩, .regular ⟨.polynomial 0,[117, 14, 29],⟨areaIndex (0,3,5),true,(81863/200000)⟩⟩,
   .regular ⟨.polynomial 47,[22, 104, 96],⟨areaIndex (1,2,4),true,(387863/1000000)⟩⟩, .regular ⟨.polynomial 48,[47, 95, 9],⟨areaIndex (2,3,8),true,(306617/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(306617/1000000)⟩, ⟨areaIndex (1,2,4),true,(387863/1000000)⟩, ⟨areaIndex (0,3,5),true,(81863/200000)⟩,
   ⟨areaIndex (0,4,7),false,(565981/1000000)⟩, ⟨areaIndex (1,4,9),true,(700563/1000000)⟩, ⟨areaIndex (1,3,4),true,(89909/125000)⟩,
   ⟨areaIndex (0,4,9),true,(700563/1000000)⟩, ⟨areaIndex (0,3,4),true,(89909/125000)⟩, ⟨areaIndex (7,8,9),true,(100713/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(15667/125000)⟩, ⟨areaIndex (3,7,8),true,(59711/500000)⟩, ⟨areaIndex (0,1,7),true,(106083/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[98, 9, 87],⟨areaIndex (2,4,5),true,(38917/125000)⟩⟩, .regular ⟨.polynomial 50,[97, 15, 9],⟨areaIndex (2,8,9),true,(158433/500000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 94, 89],⟨areaIndex (3,4,5),true,(322051/1000000)⟩⟩, .regular ⟨.polynomial 52,[132, 5, 129, 127, 37],⟨areaIndex (0,2,5),true,(206917/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[133, 8, 131, 115, 81],⟨areaIndex (0,1,9),true,(98547/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 67, 116, 10, 80],⟨areaIndex (1,2,3),true,(117351/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[130, 100, 13, 107, 36],⟨areaIndex (0,3,9),true,(6647/50000)⟩⟩, .regular ⟨.polynomial 53,[131, 17, 127, 7, 28],⟨areaIndex (2,3,7),true,(103643/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[2, 102, 13, 109, 38],⟨areaIndex (1,3,9),true,(22451/200000)⟩⟩, .regular ⟨.polynomial 55,[136, 6, 128, 14, 90],⟨areaIndex (1,4,5),true,(14923/125000)⟩⟩,
   .regular ⟨.polynomial 56,[17, 95, 127, 22, 13],⟨areaIndex (3,4,8),true,(74519/500000)⟩⟩, .regular ⟨.polynomial 57,[128, 71, 17, 96, 14],⟨areaIndex (4,8,9),true,(137827/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(137827/1000000)⟩, ⟨areaIndex (3,4,8),true,(74519/500000)⟩, ⟨areaIndex (1,4,5),true,(14923/125000)⟩,
   ⟨areaIndex (1,3,9),true,(22451/200000)⟩, ⟨areaIndex (2,3,7),true,(103643/1000000)⟩, ⟨areaIndex (0,3,9),true,(6647/50000)⟩,
   ⟨areaIndex (1,2,3),true,(117351/1000000)⟩, ⟨areaIndex (0,1,9),true,(98547/1000000)⟩, ⟨areaIndex (0,2,5),true,(206917/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(322051/1000000)⟩, ⟨areaIndex (2,8,9),true,(158433/500000)⟩, ⟨areaIndex (2,4,5),true,(38917/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 58,[115, 99, 11, 104, 84],⟨areaIndex (2,5,8),true,(7881/62500)⟩⟩, .regular ⟨.polynomial 59,[3, 133, 101, 141, 52, 15, 94],⟨areaIndex (1,5,7),true,(899/4000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 134, 102, 138, 113, 16, 95],⟨areaIndex (2,5,7),true,(33723/200000)⟩⟩, .regular ⟨.polynomial 60,[100, 8, 23, 22, 3, 135, 36],⟨areaIndex (4,7,9),true,(41507/250000)⟩⟩,
   .regular ⟨.polynomial 61,[140, 55, 8, 143, 136, 17, 92],⟨areaIndex (0,2,7),true,(153923/1000000)⟩⟩, .regular ⟨.polynomial 14,[137, 21, 107, 144, 10, 56, 93],⟨areaIndex (0,7,9),true,(33379/250000)⟩⟩,
   .regular ⟨.polynomial 62,[141, 110, 116, 20, 135, 121, 90],⟨areaIndex (0,2,8),true,(209927/1000000)⟩⟩, .regular ⟨.polynomial 16,[62, 111, 104, 21, 136, 51, 91],⟨areaIndex (0,7,8),true,(1433/10000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 112, 118, 129, 126, 123, 92],⟨areaIndex (1,2,8),true,(219643/1000000)⟩⟩, .regular ⟨.polynomial 18,[60, 113, 106, 130, 127, 53, 93],⟨areaIndex (1,7,8),true,(159563/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[150, 6, 142, 26, 33, 116, 101],⟨areaIndex (1,3,7),true,(11443/100000)⟩⟩, .regular ⟨.polynomial 20,[30, 106, 117, 40, 16, 111, 102],⟨areaIndex (3,5,7),true,(138143/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(138143/1000000)⟩, ⟨areaIndex (1,3,7),true,(11443/100000)⟩, ⟨areaIndex (1,7,8),true,(159563/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(219643/1000000)⟩, ⟨areaIndex (0,7,8),true,(1433/10000)⟩, ⟨areaIndex (0,2,8),true,(209927/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(33379/250000)⟩, ⟨areaIndex (0,2,7),true,(153923/1000000)⟩, ⟨areaIndex (4,7,9),true,(41507/250000)⟩,
   ⟨areaIndex (2,5,7),true,(33723/200000)⟩, ⟨areaIndex (1,5,7),true,(899/4000)⟩, ⟨areaIndex (2,5,8),true,(7881/62500)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[118, 39, 30, 116, 17, 111, 105],⟨areaIndex (5,8,9),true,(26153/250000)⟩⟩, .regular ⟨.polynomial 23,[149, 33, 145, 23, 8, 51, 45],⟨areaIndex (2,3,7),true,(111913/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[7, 143, 124],⟨areaIndex (0,2,4),true,(395927/1000000)⟩⟩, .regular ⟨.polynomial 26,[147, 44, 3],⟨areaIndex (0,3,5),true,(20859/50000)⟩⟩,
   .regular ⟨.polynomial 28,[145, 8, 113],⟨areaIndex (0,4,7),true,(3293/10000)⟩⟩, .regular ⟨.polynomial 29,[9, 11, 37],⟨areaIndex (0,8,9),true,(377529/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 136, 128],⟨areaIndex (1,2,4),true,(405643/1000000)⟩⟩, .regular ⟨.polynomial 64,[8, 17, 7],⟨areaIndex (1,3,5),true,(477323/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 10, 42],⟨areaIndex (1,3,8),true,(78683/200000)⟩⟩, .regular ⟨.polynomial 32,[139, 11, 118],⟨areaIndex (1,4,7),true,(345563/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[109, 62, 18],⟨areaIndex (1,4,7),false,(564481/1000000)⟩⟩, .regular ⟨.polynomial 66,[13, 63, 43],⟨areaIndex (1,8,9),true,(42359/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(42359/100000)⟩, ⟨areaIndex (1,4,7),false,(564481/1000000)⟩, ⟨areaIndex (1,4,7),true,(345563/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(78683/200000)⟩, ⟨areaIndex (1,3,5),true,(477323/1000000)⟩, ⟨areaIndex (1,2,4),true,(405643/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(377529/1000000)⟩, ⟨areaIndex (0,4,7),true,(3293/10000)⟩, ⟨areaIndex (0,3,5),true,(20859/50000)⟩,
   ⟨areaIndex (0,2,4),true,(395927/1000000)⟩, ⟨areaIndex (2,3,7),true,(111913/1000000)⟩, ⟨areaIndex (5,8,9),true,(26153/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[10, 132, 46],⟨areaIndex (2,3,8),true,(64867/200000)⟩⟩, .regular ⟨.polynomial 34,[135, 24, 124],⟨areaIndex (2,4,5),true,(9753/31250)⟩⟩,
   .regular ⟨.polynomial 35,[27, 130, 125],⟨areaIndex (3,4,5),true,(167519/500000)⟩⟩, .regular ⟨.polynomial 36,[126, 27, 14],⟨areaIndex (4,5,9),true,(335439/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[47],⟨areaIndex (0,1,3),false,(35091/125000)⟩⟩, .regular ⟨.polynomial 38,[1],⟨areaIndex (2,5,9),false,(664561/1000000)⟩⟩,
   .support 67 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [40, 62] ⟨areaIndex (0,2,9),true,(29737/250000)⟩, .support 68 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [131, 8] ⟨areaIndex (1,4,5),true,(2501/20000)⟩,
   .regular ⟨.polynomial 40,[5],⟨areaIndex (2,3,5),false,(332481/500000)⟩⟩, .regular ⟨.polynomial 41,[7],⟨areaIndex (2,3,4),false,(21497/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[127, 58, 17, 166, 41, 37, 50],⟨areaIndex (1,7,9),true,(17/100)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[68, 57, 27, 167, 4, 148, 45],⟨areaIndex (2,7,9),true,(66839/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(66839/500000)⟩, ⟨areaIndex (1,7,9),true,(17/100)⟩, ⟨areaIndex (2,3,4),false,(21497/31250)⟩,
   ⟨areaIndex (2,3,5),false,(332481/500000)⟩, ⟨areaIndex (1,4,5),true,(2501/20000)⟩, ⟨areaIndex (0,2,9),true,(29737/250000)⟩,
   ⟨areaIndex (2,5,9),false,(664561/1000000)⟩, ⟨areaIndex (0,1,3),false,(35091/125000)⟩, ⟨areaIndex (4,5,9),true,(335439/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(167519/500000)⟩, ⟨areaIndex (2,4,5),true,(9753/31250)⟩, ⟨areaIndex (2,3,8),true,(64867/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[51, 133, 28, 165, 41, 142, 138],⟨areaIndex (3,8,9),true,(49781/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[52, 134, 29, 166, 55, 33],⟨areaIndex (4,8,9),true,(28479/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[129, 0, 20, 167, 179, 19, 161],⟨areaIndex (1,2,8),true,(113719/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[71, 59, 33, 31, 58, 40, 145],⟨areaIndex (3,4,7),true,(203419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[128, 0, 18, 29, 178, 24, 171],⟨areaIndex (0,5,7),true,(218331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[129, 42, 159, 20, 179, 25, 172],⟨areaIndex (0,5,8),true,(12673/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[19, 139, 32, 160, 59, 2],⟨areaIndex (3,4,8),true,(9501/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[20, 140, 33, 161, 59, 39],⟨areaIndex (4,8,9),true,(142773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[131, 0, 20, 162, 184, 137, 49],⟨areaIndex (0,3,8),false,(585067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[132, 1, 21, 163, 52, 136],⟨areaIndex (0,8,9),false,(63063/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[133, 2, 22, 164, 133],⟨areaIndex (1,8,9),false,(13161/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[0, 67, 12, 37, 64, 4, 153],⟨areaIndex (3,4,7),true,(40819/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(40819/200000)⟩, ⟨areaIndex (1,8,9),false,(13161/20000)⟩, ⟨areaIndex (0,8,9),false,(63063/100000)⟩,
   ⟨areaIndex (0,3,8),false,(585067/1000000)⟩, ⟨areaIndex (4,8,9),true,(142773/1000000)⟩, ⟨areaIndex (3,4,8),true,(9501/62500)⟩,
   ⟨areaIndex (0,5,8),true,(12673/100000)⟩, ⟨areaIndex (0,5,7),true,(218331/1000000)⟩, ⟨areaIndex (3,4,7),true,(203419/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(113719/500000)⟩, ⟨areaIndex (4,8,9),true,(28479/200000)⟩, ⟨areaIndex (3,8,9),true,(49781/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 36, 45, 34, 189, 188, 186],⟨areaIndex (0,1,7),true,(54141/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[19, 144, 13, 46, 24, 153, 12],⟨areaIndex (3,7,8),true,(63519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[134, 149, 154, 7, 186, 35, 58],⟨areaIndex (0,2,8),true,(250167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[135, 150, 155, 8, 166, 25],⟨areaIndex (2,5,8),true,(5049/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[136, 151, 156, 9, 154, 48, 147],⟨areaIndex (7,8,9),true,(52727/500000)⟩⟩, .regular ⟨.polynomial 42,[3, 150],⟨areaIndex (0,3,4),true,(90861/125000)⟩⟩,
   .regular ⟨.polynomial 43,[151, 1],⟨areaIndex (0,4,9),true,(88163/125000)⟩⟩, .regular ⟨.polynomial 44,[5, 152],⟨areaIndex (1,3,4),true,(90861/125000)⟩⟩,
   .regular ⟨.polynomial 45,[153, 3],⟨areaIndex (1,4,9),true,(88163/125000)⟩⟩, .regular ⟨.polynomial 69,[6, 186, 167],⟨areaIndex (0,2,4),true,(436167/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[151, 190, 10],⟨areaIndex (0,4,7),false,(549637/1000000)⟩⟩, .regular ⟨.polynomial 0,[191, 18, 47],⟨areaIndex (0,3,5),true,(224737/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(224737/500000)⟩, ⟨areaIndex (0,4,7),false,(549637/1000000)⟩, ⟨areaIndex (0,2,4),true,(436167/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(88163/125000)⟩, ⟨areaIndex (1,3,4),true,(90861/125000)⟩, ⟨areaIndex (0,4,9),true,(88163/125000)⟩,
   ⟨areaIndex (0,3,4),true,(90861/125000)⟩, ⟨areaIndex (7,8,9),true,(52727/500000)⟩, ⟨areaIndex (2,5,8),true,(5049/40000)⟩,
   ⟨areaIndex (0,2,8),true,(250167/1000000)⟩, ⟨areaIndex (3,7,8),true,(63519/500000)⟩, ⟨areaIndex (0,1,7),true,(54141/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 47,[21, 178, 170],⟨areaIndex (1,2,4),true,(206719/500000)⟩⟩, .regular ⟨.polynomial 70,[47, 172, 13],⟨areaIndex (2,3,4),true,(25563/62500)⟩⟩,
   .regular ⟨.polynomial 49,[172, 10, 161],⟨areaIndex (2,4,5),true,(12489/40000)⟩⟩, .regular ⟨.polynomial 50,[171, 27, 10],⟨areaIndex (2,8,9),true,(83033/250000)⟩⟩,
   .regular ⟨.polynomial 52,[205, 4, 202, 200, 35],⟨areaIndex (0,2,5),true,(238849/1000000)⟩⟩, .regular ⟨.polynomial 3,[206, 8, 204, 188, 154],⟨areaIndex (0,1,9),true,(49563/500000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 69, 189, 10, 153],⟨areaIndex (1,2,3),true,(63777/500000)⟩⟩, .regular ⟨.polynomial 5,[203, 173, 13, 180, 33],⟨areaIndex (0,3,9),true,(2109/15625)⟩⟩,
   .regular ⟨.polynomial 54,[1, 174, 12, 181, 34],⟨areaIndex (1,3,9),true,(57757/500000)⟩⟩, .regular ⟨.polynomial 71,[208, 26, 15, 187, 157],⟨areaIndex (0,4,8),true,(11711/125000)⟩⟩,
   .regular ⟨.polynomial 56,[16, 167, 0, 22, 11],⟨areaIndex (3,4,8),true,(7889/50000)⟩⟩, .regular ⟨.polynomial 57,[1, 67, 16, 168, 12],⟨areaIndex (4,8,9),true,(147639/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(147639/1000000)⟩, ⟨areaIndex (3,4,8),true,(7889/50000)⟩, ⟨areaIndex (0,4,8),true,(11711/125000)⟩,
   ⟨areaIndex (1,3,9),true,(57757/500000)⟩, ⟨areaIndex (0,3,9),true,(2109/15625)⟩, ⟨areaIndex (1,2,3),true,(63777/500000)⟩,
   ⟨areaIndex (0,1,9),true,(49563/500000)⟩, ⟨areaIndex (0,2,5),true,(238849/1000000)⟩, ⟨areaIndex (2,8,9),true,(83033/250000)⟩,
   ⟨areaIndex (2,4,5),true,(12489/40000)⟩, ⟨areaIndex (2,3,4),true,(25563/62500)⟩, ⟨areaIndex (1,2,4),true,(206719/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 59,[40, 204, 172, 212, 50, 12, 165],⟨areaIndex (1,5,7),true,(247673/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 205, 173, 209, 184, 13, 166],⟨areaIndex (2,5,7),true,(43281/250000)⟩⟩,
   .regular ⟨.polynomial 60,[171, 6, 21, 20, 2, 206, 29],⟨areaIndex (4,7,9),true,(175939/1000000)⟩⟩, .regular ⟨.polynomial 61,[211, 53, 61, 214, 207, 14, 163],⟨areaIndex (0,2,7),true,(161281/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[208, 19, 178, 215, 8, 54, 164],⟨areaIndex (0,7,9),true,(27323/200000)⟩⟩, .regular ⟨.polynomial 16,[60, 181, 174, 17, 7, 65, 161],⟨areaIndex (0,7,8),true,(156549/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[56, 182, 175, 58, 196, 66, 162],⟨areaIndex (1,7,8),true,(81949/500000)⟩⟩, .regular ⟨.polynomial 19,[219, 4, 211, 22, 30, 185, 170],⟨areaIndex (1,3,7),true,(23379/200000)⟩⟩,
   .regular ⟨.polynomial 20,[26, 175, 186, 39, 12, 180, 171],⟨areaIndex (3,5,7),true,(143017/1000000)⟩⟩, .regular ⟨.polynomial 72,[217, 180, 19, 39, 23, 185, 174],⟨areaIndex (2,5,8),true,(138943/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[188, 40, 27, 186, 14, 181, 175],⟨areaIndex (5,8,9),true,(10621/100000)⟩⟩, .regular ⟨.polynomial 23,[219, 30, 215, 19, 7, 46, 37],⟨areaIndex (2,3,7),true,(29961/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(29961/250000)⟩, ⟨areaIndex (5,8,9),true,(10621/100000)⟩, ⟨areaIndex (2,5,8),true,(138943/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(143017/1000000)⟩, ⟨areaIndex (1,3,7),true,(23379/200000)⟩, ⟨areaIndex (1,7,8),true,(81949/500000)⟩,
   ⟨areaIndex (0,7,8),true,(156549/1000000)⟩, ⟨areaIndex (0,7,9),true,(27323/200000)⟩, ⟨areaIndex (0,2,7),true,(161281/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(175939/1000000)⟩, ⟨areaIndex (2,5,7),true,(43281/250000)⟩, ⟨areaIndex (1,5,7),true,(247673/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 63,[33, 14, 194],⟨areaIndex (0,2,4),true,(87371/200000)⟩⟩, .regular ⟨.polynomial 26,[217, 44, 4],⟨areaIndex (0,3,5),true,(113587/250000)⟩⟩,
   .regular ⟨.polynomial 27,[218, 8, 36],⟨areaIndex (0,3,8),true,(376587/1000000)⟩⟩, .regular ⟨.polynomial 28,[17, 9, 184],⟨areaIndex (0,4,7),true,(343237/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[8, 15, 7],⟨areaIndex (1,3,5),true,(101517/200000)⟩⟩, .regular ⟨.polynomial 31,[9, 10, 39],⟨areaIndex (1,3,8),true,(407831/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[208, 11, 187],⟨areaIndex (1,4,7),true,(174949/500000)⟩⟩, .regular ⟨.polynomial 65,[178, 56, 16],⟨areaIndex (1,4,7),false,(136971/250000)⟩⟩,
   .regular ⟨.polynomial 66,[13, 57, 39],⟨areaIndex (1,8,9),true,(54919/125000)⟩⟩, .regular ⟨.polynomial 33,[9, 201, 43],⟨areaIndex (2,3,8),true,(169941/500000)⟩⟩,
   .regular ⟨.polynomial 34,[204, 12, 193],⟨areaIndex (2,4,5),true,(324943/1000000)⟩⟩, .regular ⟨.polynomial 36,[194, 23, 12],⟨areaIndex (4,5,9),true,(346849/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(346849/1000000)⟩, ⟨areaIndex (2,4,5),true,(324943/1000000)⟩, ⟨areaIndex (2,3,8),true,(169941/500000)⟩,
   ⟨areaIndex (1,8,9),true,(54919/125000)⟩, ⟨areaIndex (1,4,7),false,(136971/250000)⟩, ⟨areaIndex (1,4,7),true,(174949/500000)⟩,
   ⟨areaIndex (1,3,8),true,(407831/1000000)⟩, ⟨areaIndex (1,3,5),true,(101517/200000)⟩, ⟨areaIndex (0,4,7),true,(343237/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(376587/1000000)⟩, ⟨areaIndex (0,3,5),true,(113587/250000)⟩, ⟨areaIndex (0,2,4),true,(87371/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 37,[42],⟨areaIndex (0,1,3),false,(34139/125000)⟩⟩, .regular ⟨.polynomial 38,[1],⟨areaIndex (2,5,9),false,(653151/1000000)⟩⟩,
   .support 67 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [34, 52] ⟨areaIndex (0,2,9),true,(31847/250000)⟩, .support 68 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [199, 7] ⟨areaIndex (1,4,5),true,(129577/1000000)⟩,
   .regular ⟨.polynomial 41,[5],⟨areaIndex (2,3,4),false,(675057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[194, 53, 13, 233, 35, 32, 44],⟨areaIndex (1,7,9),true,(43087/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[195, 31, 32, 15, 243, 35, 41],⟨areaIndex (1,2,8),true,(239339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[58, 53, 25, 235, 4, 216, 39],⟨areaIndex (2,7,9),true,(69239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[45, 201, 26, 34, 36, 210, 206],⟨areaIndex (3,8,9),true,(50051/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[59, 52, 28, 27, 51, 34, 211],⟨areaIndex (3,4,7),true,(26629/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[194, 0, 15, 26, 244, 20, 237],⟨areaIndex (0,5,7),true,(117227/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[195, 36, 225, 17, 246, 53],⟨areaIndex (0,4,8),true,(94373/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(94373/1000000)⟩, ⟨areaIndex (0,5,7),true,(117227/500000)⟩, ⟨areaIndex (3,4,7),true,(26629/125000)⟩,
   ⟨areaIndex (3,8,9),true,(50051/500000)⟩, ⟨areaIndex (2,7,9),true,(69239/500000)⟩, ⟨areaIndex (1,2,8),true,(239339/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(43087/250000)⟩, ⟨areaIndex (2,3,4),false,(675057/1000000)⟩, ⟨areaIndex (1,4,5),true,(129577/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(31847/250000)⟩, ⟨areaIndex (2,5,9),false,(653151/1000000)⟩, ⟨areaIndex (0,1,3),false,(34139/125000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[196, 37, 226, 18, 246, 22, 239],⟨areaIndex (0,5,8),true,(130597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[17, 206, 30, 227, 53, 3],⟨areaIndex (3,4,8),true,(31909/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[18, 207, 31, 228, 53, 35],⟨areaIndex (4,8,9),true,(29917/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[198, 36, 9, 20, 45, 202],⟨areaIndex (0,7,9),false,(341943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[199, 1, 19, 230, 252, 205, 44],⟨areaIndex (0,3,8),false,(288617/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[200, 2, 20, 231, 47, 204],⟨areaIndex (0,8,9),false,(623091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[201, 3, 21, 232, 201],⟨areaIndex (1,8,9),false,(325619/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[0, 62, 13, 36, 59, 5, 221],⟨areaIndex (3,4,7),true,(42651/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[18, 211, 12, 42, 22, 220, 11],⟨areaIndex (3,7,8),true,(26007/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[201, 216, 221, 7, 253, 32, 52],⟨areaIndex (0,2,8),true,(69547/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[202, 217, 222, 8, 220, 43, 213],⟨areaIndex (7,8,9),true,(13393/125000)⟩⟩, .regular ⟨.polynomial 42,[2, 216],⟨areaIndex (0,3,4),true,(145977/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(145977/200000)⟩, ⟨areaIndex (7,8,9),true,(13393/125000)⟩, ⟨areaIndex (0,2,8),true,(69547/250000)⟩,
   ⟨areaIndex (3,7,8),true,(26007/200000)⟩, ⟨areaIndex (3,4,7),true,(42651/200000)⟩, ⟨areaIndex (1,8,9),false,(325619/500000)⟩,
   ⟨areaIndex (0,8,9),false,(623091/1000000)⟩, ⟨areaIndex (0,3,8),false,(288617/500000)⟩, ⟨areaIndex (0,7,9),false,(341943/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(29917/200000)⟩, ⟨areaIndex (3,4,8),true,(31909/200000)⟩, ⟨areaIndex (0,5,8),true,(130597/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 43,[217, 1],⟨areaIndex (0,4,9),true,(353497/500000)⟩⟩, .regular ⟨.polynomial 44,[4, 218],⟨areaIndex (1,3,4),true,(145977/200000)⟩⟩,
   .regular ⟨.polynomial 45,[219, 3],⟨areaIndex (1,4,9),true,(353497/500000)⟩⟩, .regular ⟨.polynomial 69,[5, 15, 233],⟨areaIndex (0,2,4),true,(465561/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[217, 256, 8],⟨areaIndex (0,4,7),false,(540477/1000000)⟩⟩, .regular ⟨.polynomial 0,[257, 18, 44],⟨areaIndex (0,3,5),true,(470471/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[18, 48, 223],⟨areaIndex (0,4,7),true,(171961/500000)⟩⟩, .regular ⟨.polynomial 47,[24, 245, 237],⟨areaIndex (1,2,4),true,(425339/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[44, 239, 12],⟨areaIndex (2,3,4),true,(426099/1000000)⟩⟩, .regular ⟨.polynomial 74,[240, 25, 54],⟨areaIndex (2,4,9),true,(407417/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[238, 26, 11],⟨areaIndex (2,8,9),true,(169311/500000)⟩⟩, .regular ⟨.polynomial 52,[272, 5, 269, 267, 34],⟨areaIndex (0,2,5),true,(252659/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(252659/1000000)⟩, ⟨areaIndex (2,8,9),true,(169311/500000)⟩, ⟨areaIndex (2,4,9),true,(407417/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(426099/1000000)⟩, ⟨areaIndex (1,2,4),true,(425339/1000000)⟩, ⟨areaIndex (0,4,7),true,(171961/500000)⟩,
   ⟨areaIndex (0,3,5),true,(470471/1000000)⟩, ⟨areaIndex (0,4,7),false,(540477/1000000)⟩, ⟨areaIndex (0,2,4),true,(465561/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(353497/500000)⟩, ⟨areaIndex (1,3,4),true,(145977/200000)⟩, ⟨areaIndex (0,4,9),true,(353497/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 3,[273, 9, 271, 255, 221],⟨areaIndex (0,1,9),true,(99333/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 64, 256, 11, 220],⟨areaIndex (1,2,3),true,(130911/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[274, 18, 266, 12, 227],⟨areaIndex (1,3,7),true,(118767/1000000)⟩⟩, .regular ⟨.polynomial 5,[271, 241, 15, 248, 34],⟨areaIndex (0,3,9),true,(68979/500000)⟩⟩,
   .regular ⟨.polynomial 54,[2, 242, 14, 249, 35],⟨areaIndex (1,3,9),true,(29647/250000)⟩⟩, .regular ⟨.polynomial 71,[276, 27, 17, 255, 225],⟨areaIndex (0,4,8),true,(47447/500000)⟩⟩,
   .regular ⟨.polynomial 56,[18, 235, 0, 22, 13],⟨areaIndex (3,4,8),true,(163033/1000000)⟩⟩, .regular ⟨.polynomial 57,[1, 64, 18, 236, 14],⟨areaIndex (4,8,9),true,(152543/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[40, 272, 240, 280, 49, 14, 233],⟨areaIndex (1,5,7),true,(64787/250000)⟩⟩, .regular ⟨.polynomial 10,[46, 273, 241, 277, 252, 15, 234],⟨areaIndex (2,5,7),true,(176827/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[239, 6, 23, 22, 2, 274, 29],⟨areaIndex (4,7,9),true,(91141/500000)⟩⟩, .regular ⟨.polynomial 61,[279, 52, 59, 282, 275, 15, 231],⟨areaIndex (0,2,7),true,(82389/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(82389/500000)⟩, ⟨areaIndex (4,7,9),true,(91141/500000)⟩, ⟨areaIndex (2,5,7),true,(176827/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(64787/250000)⟩, ⟨areaIndex (4,8,9),true,(152543/1000000)⟩, ⟨areaIndex (3,4,8),true,(163033/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(47447/500000)⟩, ⟨areaIndex (1,3,9),true,(29647/250000)⟩, ⟨areaIndex (0,3,9),true,(68979/500000)⟩,
   ⟨areaIndex (1,3,7),true,(118767/1000000)⟩, ⟨areaIndex (1,2,3),true,(130911/1000000)⟩, ⟨areaIndex (0,1,9),true,(99333/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 76,[276, 14, 246, 20, 8, 255, 43],⟨areaIndex (0,7,9),true,(17409/125000)⟩⟩, .regular ⟨.polynomial 16,[18, 249, 242, 19, 7, 64, 229],⟨areaIndex (0,7,8),true,(163777/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[55, 250, 243, 57, 264, 65, 230],⟨areaIndex (1,7,8),true,(170629/1000000)⟩⟩, .regular ⟨.polynomial 20,[27, 242, 253, 40, 11, 247, 238],⟨areaIndex (3,5,7),true,(14599/100000)⟩⟩,
   .regular ⟨.polynomial 72,[284, 247, 19, 39, 24, 252, 241],⟨areaIndex (2,5,8),true,(5867/40000)⟩⟩, .regular ⟨.polynomial 21,[255, 40, 28, 253, 13, 248, 242],⟨areaIndex (5,8,9),true,(26787/250000)⟩⟩,
   .regular ⟨.polynomial 23,[286, 31, 282, 19, 6, 45, 36],⟨areaIndex (2,3,7),true,(123701/1000000)⟩⟩, .regular ⟨.polynomial 63,[33, 13, 261],⟨areaIndex (0,2,4),true,(233041/500000)⟩⟩,
   .regular ⟨.polynomial 26,[284, 45, 4],⟨areaIndex (0,3,5),true,(118361/250000)⟩⟩, .regular ⟨.polynomial 27,[285, 7, 36],⟨areaIndex (0,3,8),true,(96703/250000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 8, 251],⟨areaIndex (0,4,7),true,(351671/1000000)⟩⟩, .regular ⟨.polynomial 64,[20, 14, 7],⟨areaIndex (1,3,5),true,(104781/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(104781/200000)⟩, ⟨areaIndex (0,4,7),true,(351671/1000000)⟩, ⟨areaIndex (0,3,8),true,(96703/250000)⟩,
   ⟨areaIndex (0,3,5),true,(118361/250000)⟩, ⟨areaIndex (0,2,4),true,(233041/500000)⟩, ⟨areaIndex (2,3,7),true,(123701/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(26787/250000)⟩, ⟨areaIndex (2,5,8),true,(5867/40000)⟩, ⟨areaIndex (3,5,7),true,(14599/100000)⟩,
   ⟨areaIndex (1,7,8),true,(170629/1000000)⟩, ⟨areaIndex (0,7,8),true,(163777/1000000)⟩, ⟨areaIndex (0,7,9),true,(17409/125000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 31,[21, 9, 39],⟨areaIndex (1,3,8),true,(419431/1000000)⟩⟩, .regular ⟨.polynomial 32,[275, 10, 254],⟨areaIndex (1,4,7),true,(356629/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[245, 56, 15],⟨areaIndex (1,4,7),false,(539193/1000000)⟩⟩, .regular ⟨.polynomial 65,[1, 57, 16],⟨areaIndex (1,4,9),true,(711259/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[13, 58, 41],⟨areaIndex (1,8,9),true,(450121/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 269, 44],⟨areaIndex (2,3,8),true,(21671/62500)⟩⟩,
   .regular ⟨.polynomial 34,[272, 13, 261],⟨areaIndex (2,4,5),true,(13307/40000)⟩⟩, .regular ⟨.polynomial 36,[262, 23, 13],⟨areaIndex (4,5,9),true,(352691/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[44],⟨areaIndex (0,1,3),false,(54023/200000)⟩⟩, .regular ⟨.polynomial 38,[1],⟨areaIndex (2,5,9),false,(647309/1000000)⟩⟩,
   .support 67 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [35, 52] ⟨areaIndex (0,2,9),true,(132373/1000000)⟩, .support 68 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [267, 8] ⟨areaIndex (1,4,5),true,(131947/1000000)⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(131947/1000000)⟩, ⟨areaIndex (0,2,9),true,(132373/1000000)⟩, ⟨areaIndex (2,5,9),false,(647309/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(54023/200000)⟩, ⟨areaIndex (4,5,9),true,(352691/1000000)⟩, ⟨areaIndex (2,4,5),true,(13307/40000)⟩,
   ⟨areaIndex (2,3,8),true,(21671/62500)⟩, ⟨areaIndex (1,8,9),true,(450121/1000000)⟩, ⟨areaIndex (1,4,9),true,(711259/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(539193/1000000)⟩, ⟨areaIndex (1,4,7),true,(356629/1000000)⟩, ⟨areaIndex (1,3,8),true,(419431/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 41,[5],⟨areaIndex (2,3,4),false,(26693/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[262, 53, 14, 301, 36, 32, 9],⟨areaIndex (1,7,9),true,(8727/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[263, 31, 32, 16, 311, 36, 42],⟨areaIndex (1,2,8),true,(24907/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[58, 54, 25, 303, 4, 284, 40],⟨areaIndex (2,7,9),true,(70721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[47, 269, 26, 34, 36, 278, 274],⟨areaIndex (3,8,9),true,(20147/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[59, 54, 28, 27, 53, 34, 279],⟨areaIndex (3,4,7),true,(218169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[262, 0, 16, 39, 312, 21, 305],⟨areaIndex (0,5,7),true,(122397/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[263, 36, 293, 18, 314, 55],⟨areaIndex (0,4,8),true,(95309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[264, 37, 294, 19, 314, 23, 307],⟨areaIndex (0,5,8),true,(16573/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[18, 274, 30, 295, 44, 268, 65],⟨areaIndex (0,8,9),false,(38559/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[19, 275, 31, 296, 56, 4],⟨areaIndex (3,4,8),true,(511/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[20, 276, 32, 297, 19, 36],⟨areaIndex (4,8,9),true,(154117/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(154117/1000000)⟩, ⟨areaIndex (3,4,8),true,(511/3125)⟩, ⟨areaIndex (0,8,9),false,(38559/62500)⟩,
   ⟨areaIndex (0,5,8),true,(16573/125000)⟩, ⟨areaIndex (0,4,8),true,(95309/1000000)⟩, ⟨areaIndex (0,5,7),true,(122397/500000)⟩,
   ⟨areaIndex (3,4,7),true,(218169/1000000)⟩, ⟨areaIndex (3,8,9),true,(20147/200000)⟩, ⟨areaIndex (2,7,9),true,(70721/500000)⟩,
   ⟨areaIndex (1,2,8),true,(24907/100000)⟩, ⟨areaIndex (1,7,9),true,(8727/50000)⟩, ⟨areaIndex (2,3,4),false,(26693/40000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[267, 37, 10, 22, 47, 271],⟨areaIndex (0,7,9),false,(82089/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[268, 1, 20, 299, 321, 274, 45],⟨areaIndex (0,3,8),false,(571853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[16, 277, 10, 40, 20, 286, 9],⟨areaIndex (3,7,8),true,(131567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[267, 282, 287, 4, 319, 31, 51],⟨areaIndex (0,2,8),true,(18267/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[268, 283, 288, 5, 286, 41, 279],⟨areaIndex (7,8,9),true,(54113/500000)⟩⟩, .regular ⟨.polynomial 42,[2, 282],⟨areaIndex (0,3,4),true,(731417/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[283, 1],⟨areaIndex (0,4,9),true,(177019/250000)⟩⟩, .regular ⟨.polynomial 44,[4, 284],⟨areaIndex (1,3,4),true,(731417/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[4, 12, 298],⟨areaIndex (0,2,4),true,(480581/1000000)⟩⟩, .regular ⟨.polynomial 46,[282, 321, 15],⟨areaIndex (0,4,7),false,(535563/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[322, 15, 42],⟨areaIndex (0,3,5),true,(60473/125000)⟩⟩, .regular ⟨.polynomial 73,[15, 45, 288],⟨areaIndex (0,4,7),true,(176043/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(176043/500000)⟩, ⟨areaIndex (0,3,5),true,(60473/125000)⟩, ⟨areaIndex (0,4,7),false,(535563/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(480581/1000000)⟩, ⟨areaIndex (1,3,4),true,(731417/1000000)⟩, ⟨areaIndex (0,4,9),true,(177019/250000)⟩,
   ⟨areaIndex (0,3,4),true,(731417/1000000)⟩, ⟨areaIndex (7,8,9),true,(54113/500000)⟩, ⟨areaIndex (0,2,8),true,(18267/62500)⟩,
   ⟨areaIndex (3,7,8),true,(131567/1000000)⟩, ⟨areaIndex (0,3,8),false,(571853/1000000)⟩, ⟨areaIndex (0,7,9),false,(82089/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 47,[21, 310, 302],⟨areaIndex (1,2,4),true,(43507/100000)⟩⟩, .regular ⟨.polynomial 77,[35, 23, 50],⟨areaIndex (1,4,9),true,(713451/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[43, 305, 20],⟨areaIndex (2,3,4),true,(43487/100000)⟩⟩, .regular ⟨.polynomial 74,[306, 23, 52],⟨areaIndex (2,4,9),true,(104181/250000)⟩⟩,
   .regular ⟨.polynomial 50,[304, 24, 11],⟨areaIndex (2,8,9),true,(85667/250000)⟩⟩, .regular ⟨.polynomial 52,[338, 6, 335, 333, 32],⟨areaIndex (0,2,5),true,(130023/500000)⟩⟩,
   .regular ⟨.polynomial 3,[339, 4, 337, 321, 287],⟨areaIndex (0,1,9),true,(100121/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 62, 322, 11, 286],⟨areaIndex (1,2,3),true,(2091/15625)⟩⟩,
   .regular ⟨.polynomial 75,[340, 26, 332, 12, 293],⟨areaIndex (1,3,7),true,(4793/40000)⟩⟩, .regular ⟨.polynomial 5,[337, 307, 15, 314, 32],⟨areaIndex (0,3,9),true,(13977/100000)⟩⟩,
   .regular ⟨.polynomial 54,[2, 308, 14, 315, 33],⟨areaIndex (1,3,9),true,(60291/500000)⟩⟩, .regular ⟨.polynomial 71,[342, 24, 17, 321, 291],⟨areaIndex (0,4,8),true,(47763/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(47763/500000)⟩, ⟨areaIndex (1,3,9),true,(60291/500000)⟩, ⟨areaIndex (0,3,9),true,(13977/100000)⟩,
   ⟨areaIndex (1,3,7),true,(4793/40000)⟩, ⟨areaIndex (1,2,3),true,(2091/15625)⟩, ⟨areaIndex (0,1,9),true,(100121/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(130023/500000)⟩, ⟨areaIndex (2,8,9),true,(85667/250000)⟩, ⟨areaIndex (2,4,9),true,(104181/250000)⟩,
   ⟨areaIndex (2,3,4),true,(43487/100000)⟩, ⟨areaIndex (1,4,9),true,(713451/1000000)⟩, ⟨areaIndex (1,2,4),true,(43507/100000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 56,[18, 301, 0, 30, 14],⟨areaIndex (3,4,8),true,(165923/1000000)⟩⟩, .regular ⟨.polynomial 57,[1, 62, 18, 302, 15],⟨areaIndex (4,8,9),true,(155469/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[38, 338, 306, 346, 48, 15, 299],⟨areaIndex (1,5,7),true,(67189/250000)⟩⟩, .regular ⟨.polynomial 10,[44, 339, 307, 343, 318, 16, 300],⟨areaIndex (2,5,7),true,(89569/500000)⟩⟩,
   .regular ⟨.polynomial 60,[305, 6, 23, 22, 2, 340, 26],⟨areaIndex (4,7,9),true,(93219/500000)⟩⟩, .regular ⟨.polynomial 76,[341, 13, 311, 20, 7, 320, 40],⟨areaIndex (0,7,9),true,(144529/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 314, 307, 19, 6, 62, 294],⟨areaIndex (0,7,8),true,(168127/1000000)⟩⟩, .regular ⟨.polynomial 18,[53, 315, 308, 55, 329, 63, 295],⟨areaIndex (1,7,8),true,(43767/250000)⟩⟩,
   .regular ⟨.polynomial 78,[23, 314, 16, 344, 45, 38, 303],⟨areaIndex (2,3,7),true,(127943/1000000)⟩⟩, .regular ⟨.polynomial 20,[27, 308, 319, 38, 11, 313, 304],⟨areaIndex (3,5,7),true,(9239/62500)⟩⟩,
   .regular ⟨.polynomial 72,[350, 313, 19, 37, 25, 318, 307],⟨areaIndex (2,5,8),true,(75349/500000)⟩⟩, .regular ⟨.polynomial 21,[321, 38, 28, 319, 13, 314, 308],⟨areaIndex (5,8,9),true,(26921/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(26921/250000)⟩, ⟨areaIndex (2,5,8),true,(75349/500000)⟩, ⟨areaIndex (3,5,7),true,(9239/62500)⟩,
   ⟨areaIndex (2,3,7),true,(127943/1000000)⟩, ⟨areaIndex (1,7,8),true,(43767/250000)⟩, ⟨areaIndex (0,7,8),true,(168127/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(144529/1000000)⟩, ⟨areaIndex (4,7,9),true,(93219/500000)⟩, ⟨areaIndex (2,5,7),true,(89569/500000)⟩,
   ⟨areaIndex (1,5,7),true,(67189/250000)⟩, ⟨areaIndex (4,8,9),true,(155469/1000000)⟩, ⟨areaIndex (3,4,8),true,(165923/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 63,[32, 12, 326],⟨areaIndex (0,2,4),true,(240399/500000)⟩⟩, .regular ⟨.polynomial 26,[349, 42, 3],⟨areaIndex (0,3,5),true,(242809/500000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 7, 315],⟨areaIndex (0,4,7),true,(356653/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 9, 34],⟨areaIndex (0,8,9),true,(210441/500000)⟩⟩,
   .regular ⟨.polynomial 64,[19, 13, 6],⟨areaIndex (1,3,5),true,(107281/200000)⟩⟩, .regular ⟨.polynomial 31,[20, 9, 38],⟨areaIndex (1,3,8),true,(21323/50000)⟩⟩,
   .regular ⟨.polynomial 32,[340, 10, 319],⟨areaIndex (1,4,7),true,(90267/250000)⟩⟩, .regular ⟨.polynomial 65,[310, 53, 14],⟨areaIndex (1,4,7),false,(106569/200000)⟩⟩,
   .regular ⟨.polynomial 65,[1, 54, 15],⟨areaIndex (1,4,9),true,(361023/500000)⟩⟩, .regular ⟨.polynomial 66,[13, 55, 40],⟨areaIndex (1,8,9),true,(228917/500000)⟩⟩,
   .regular ⟨.polynomial 79,[13, 18, 12],⟨areaIndex (2,3,5),true,(90981/200000)⟩⟩, .regular ⟨.polynomial 33,[14, 335, 44],⟨areaIndex (2,3,8),true,(35251/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(35251/100000)⟩, ⟨areaIndex (2,3,5),true,(90981/200000)⟩, ⟨areaIndex (1,8,9),true,(228917/500000)⟩,
   ⟨areaIndex (1,4,9),true,(361023/500000)⟩, ⟨areaIndex (1,4,7),false,(106569/200000)⟩, ⟨areaIndex (1,4,7),true,(90267/250000)⟩,
   ⟨areaIndex (1,3,8),true,(21323/50000)⟩, ⟨areaIndex (1,3,5),true,(107281/200000)⟩, ⟨areaIndex (0,8,9),true,(210441/500000)⟩,
   ⟨areaIndex (0,4,7),true,(356653/1000000)⟩, ⟨areaIndex (0,3,5),true,(242809/500000)⟩, ⟨areaIndex (0,2,4),true,(240399/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 34,[338, 13, 327],⟨areaIndex (2,4,5),true,(168349/500000)⟩⟩, .regular ⟨.polynomial 35,[24, 333, 328],⟨areaIndex (3,4,5),true,(351923/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[329, 24, 14],⟨areaIndex (4,5,9),true,(356153/1000000)⟩⟩, .regular ⟨.polynomial 37,[45],⟨areaIndex (0,1,3),false,(268583/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[1],⟨areaIndex (2,5,9),false,(643847/1000000)⟩⟩, .support 67 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [36, 55] ⟨areaIndex (0,2,9),true,(68007/500000)⟩,
   .support 68 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [334, 10] ⟨areaIndex (1,4,5),true,(66839/500000)⟩, .regular ⟨.polynomial 40,[5],⟨areaIndex (2,3,5),false,(648077/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[9],⟨areaIndex (3,4,5),false,(109019/200000)⟩⟩, .regular ⟨.polynomial 41,[8],⟨areaIndex (2,3,4),false,(331651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[331, 64, 19, 370, 39, 35, 13],⟨areaIndex (1,7,9),true,(177047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[57, 56, 28, 371, 5, 352, 42],⟨areaIndex (2,7,9),true,(143499/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(143499/1000000)⟩, ⟨areaIndex (1,7,9),true,(177047/1000000)⟩, ⟨areaIndex (2,3,4),false,(331651/500000)⟩,
   ⟨areaIndex (3,4,5),false,(109019/200000)⟩, ⟨areaIndex (2,3,5),false,(648077/1000000)⟩, ⟨areaIndex (1,4,5),true,(66839/500000)⟩,
   ⟨areaIndex (0,2,9),true,(68007/500000)⟩, ⟨areaIndex (2,5,9),false,(643847/1000000)⟩, ⟨areaIndex (0,1,3),false,(268583/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(356153/1000000)⟩, ⟨areaIndex (3,4,5),true,(351923/1000000)⟩, ⟨areaIndex (2,4,5),true,(168349/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[50, 337, 29, 36, 38, 346, 342],⟨areaIndex (3,8,9),true,(101121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[51, 338, 30, 37, 54, 32],⟨areaIndex (4,8,9),true,(15621/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[333, 0, 22, 38, 383, 49, 365],⟨areaIndex (1,2,8),true,(256983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[65, 58, 33, 32, 57, 38, 349],⟨areaIndex (3,4,7),true,(55519/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[332, 0, 21, 43, 382, 26, 375],⟨areaIndex (0,5,7),true,(251601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[333, 40, 363, 23, 384, 59],⟨areaIndex (0,4,8),true,(23953/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[334, 41, 364, 24, 384, 28, 377],⟨areaIndex (0,5,8),true,(2677/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[23, 344, 35, 365, 48, 338, 66],⟨areaIndex (0,8,9),false,(305663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[24, 345, 36, 366, 60, 4],⟨areaIndex (3,4,8),true,(166417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[25, 346, 37, 367, 24, 40],⟨areaIndex (4,8,9),true,(79281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[337, 41, 11, 27, 51, 341],⟨areaIndex (0,7,9),false,(319287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[338, 42, 12, 28, 338],⟨areaIndex (1,4,7),false,(265169/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(265169/500000)⟩, ⟨areaIndex (0,7,9),false,(319287/1000000)⟩, ⟨areaIndex (4,8,9),true,(79281/500000)⟩,
   ⟨areaIndex (3,4,8),true,(166417/1000000)⟩, ⟨areaIndex (0,8,9),false,(305663/500000)⟩, ⟨areaIndex (0,5,8),true,(2677/20000)⟩,
   ⟨areaIndex (0,4,8),true,(23953/250000)⟩, ⟨areaIndex (0,5,7),true,(251601/1000000)⟩, ⟨areaIndex (3,4,7),true,(55519/250000)⟩,
   ⟨areaIndex (1,2,8),true,(256983/1000000)⟩, ⟨areaIndex (4,8,9),true,(15621/100000)⟩, ⟨areaIndex (3,8,9),true,(101121/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[339, 2, 26, 370, 392, 345, 50],⟨areaIndex (0,3,8),false,(141673/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[17, 39, 45, 40, 394, 393, 391],⟨areaIndex (0,1,7),true,(109659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[21, 349, 14, 46, 26, 358, 13],⟨areaIndex (3,7,8),true,(16593/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[18, 354, 359, 6, 391, 38, 57],⟨areaIndex (0,2,8),true,(59933/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[19, 355, 360, 7, 358, 47, 351],⟨areaIndex (7,8,9),true,(108941/1000000)⟩⟩, .regular ⟨.polynomial 42,[2, 354],⟨areaIndex (0,3,4),true,(366297/500000)⟩⟩,
   .regular ⟨.polynomial 43,[355, 1],⟨areaIndex (0,4,9),true,(708791/1000000)⟩⟩, .regular ⟨.polynomial 44,[4, 356],⟨areaIndex (1,3,4),true,(366297/500000)⟩⟩,
   .regular ⟨.polynomial 69,[4, 14, 370],⟨areaIndex (0,2,4),true,(488477/1000000)⟩⟩, .regular ⟨.polynomial 46,[354, 393, 17],⟨areaIndex (0,4,7),false,(66457/125000)⟩⟩,
   .regular ⟨.polynomial 0,[394, 17, 48],⟨areaIndex (0,3,5),true,(19697/40000)⟩⟩, .regular ⟨.polynomial 73,[17, 52, 360],⟨areaIndex (0,4,7),true,(356939/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(356939/1000000)⟩, ⟨areaIndex (0,3,5),true,(19697/40000)⟩, ⟨areaIndex (0,4,7),false,(66457/125000)⟩,
   ⟨areaIndex (0,2,4),true,(488477/1000000)⟩, ⟨areaIndex (1,3,4),true,(366297/500000)⟩, ⟨areaIndex (0,4,9),true,(708791/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(366297/500000)⟩, ⟨areaIndex (7,8,9),true,(108941/1000000)⟩, ⟨areaIndex (0,2,8),true,(59933/200000)⟩,
   ⟨areaIndex (3,7,8),true,(16593/125000)⟩, ⟨areaIndex (0,1,7),true,(109659/1000000)⟩, ⟨areaIndex (0,3,8),false,(141673/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 47,[21, 382, 374],⟨areaIndex (1,2,4),true,(442983/1000000)⟩⟩, .regular ⟨.polynomial 77,[42, 26, 56],⟨areaIndex (1,4,9),true,(724553/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[53, 377, 22],⟨areaIndex (2,3,4),true,(443019/1000000)⟩⟩, .regular ⟨.polynomial 74,[378, 27, 58],⟨areaIndex (2,4,9),true,(422937/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[376, 28, 11],⟨areaIndex (2,8,9),true,(2159/6250)⟩⟩, .regular ⟨.polynomial 52,[410, 6, 407, 405, 37],⟨areaIndex (0,2,5),true,(264521/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[411, 4, 409, 393, 359],⟨areaIndex (0,1,9),true,(50739/500000)⟩⟩, .regular ⟨.polynomial 4,[6, 68, 394, 11, 358],⟨areaIndex (1,2,3),true,(27197/200000)⟩⟩,
   .regular ⟨.polynomial 5,[408, 378, 14, 385, 34],⟨areaIndex (0,3,9),true,(140783/1000000)⟩⟩, .regular ⟨.polynomial 54,[1, 379, 13, 386, 35],⟨areaIndex (1,3,9),true,(121781/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[413, 25, 16, 392, 362],⟨areaIndex (0,4,8),true,(95993/1000000)⟩⟩, .regular ⟨.polynomial 56,[17, 372, 0, 31, 13],⟨areaIndex (3,4,8),true,(33649/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(33649/200000)⟩, ⟨areaIndex (0,4,8),true,(95993/1000000)⟩, ⟨areaIndex (1,3,9),true,(121781/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(140783/1000000)⟩, ⟨areaIndex (1,2,3),true,(27197/200000)⟩, ⟨areaIndex (0,1,9),true,(50739/500000)⟩,
   ⟨areaIndex (0,2,5),true,(264521/1000000)⟩, ⟨areaIndex (2,8,9),true,(2159/6250)⟩, ⟨areaIndex (2,4,9),true,(422937/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(443019/1000000)⟩, ⟨areaIndex (1,4,9),true,(724553/1000000)⟩, ⟨areaIndex (1,2,4),true,(442983/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 80,[394, 67, 10, 373, 24],⟨areaIndex (4,8,9),true,(159751/1000000)⟩⟩, .regular ⟨.polynomial 59,[42, 409, 377, 417, 54, 14, 370],⟨areaIndex (1,5,7),true,(275167/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 410, 378, 414, 389, 15, 371],⟨areaIndex (2,5,7),true,(180529/1000000)⟩⟩, .regular ⟨.polynomial 60,[376, 6, 22, 21, 2, 411, 26],⟨areaIndex (4,7,9),true,(95077/500000)⟩⟩,
   .regular ⟨.polynomial 76,[412, 12, 382, 19, 7, 391, 42],⟨areaIndex (0,7,9),true,(73763/500000)⟩⟩, .regular ⟨.polynomial 16,[17, 385, 378, 18, 6, 67, 44],⟨areaIndex (0,7,8),true,(2671/15625)⟩⟩,
   .regular ⟨.polynomial 18,[59, 386, 379, 61, 400, 68, 45],⟨areaIndex (1,7,8),true,(8917/50000)⟩⟩, .regular ⟨.polynomial 78,[22, 385, 15, 415, 49, 39, 374],⟨areaIndex (2,3,7),true,(130947/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[424, 4, 416, 18, 30, 390, 375],⟨areaIndex (1,3,7),true,(121561/1000000)⟩⟩, .regular ⟨.polynomial 20,[27, 380, 391, 40, 12, 385, 376],⟨areaIndex (3,5,7),true,(148991/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[422, 385, 19, 39, 25, 390, 379],⟨areaIndex (2,5,8),true,(4797/31250)⟩⟩, .regular ⟨.polynomial 21,[393, 40, 28, 391, 14, 386, 380],⟨areaIndex (5,8,9),true,(108013/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(108013/1000000)⟩, ⟨areaIndex (2,5,8),true,(4797/31250)⟩, ⟨areaIndex (3,5,7),true,(148991/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(121561/1000000)⟩, ⟨areaIndex (2,3,7),true,(130947/1000000)⟩, ⟨areaIndex (1,7,8),true,(8917/50000)⟩,
   ⟨areaIndex (0,7,8),true,(2671/15625)⟩, ⟨areaIndex (0,7,9),true,(73763/500000)⟩, ⟨areaIndex (4,7,9),true,(95077/500000)⟩,
   ⟨areaIndex (2,5,7),true,(180529/1000000)⟩, ⟨areaIndex (1,5,7),true,(275167/1000000)⟩, ⟨areaIndex (4,8,9),true,(159751/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 63,[32, 13, 398],⟨areaIndex (0,2,4),true,(244329/500000)⟩⟩, .regular ⟨.polynomial 26,[421, 44, 3],⟨areaIndex (0,3,5),true,(61699/125000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 8, 387],⟨areaIndex (0,4,7),true,(359937/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 10, 34],⟨areaIndex (0,8,9),true,(427411/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[7, 14, 6],⟨areaIndex (1,3,5),true,(545719/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 10, 38],⟨areaIndex (1,3,8),true,(86529/200000)⟩⟩,
   .regular ⟨.polynomial 32,[412, 11, 391],⟨areaIndex (1,4,7),true,(18217/50000)⟩⟩, .regular ⟨.polynomial 65,[382, 56, 15],⟨areaIndex (1,4,7),false,(263311/500000)⟩⟩,
   .regular ⟨.polynomial 65,[1, 57, 16],⟨areaIndex (1,4,9),true,(731541/1000000)⟩⟩, .regular ⟨.polynomial 66,[14, 58, 40],⟨areaIndex (1,8,9),true,(58041/125000)⟩⟩,
   .regular ⟨.polynomial 79,[14, 19, 12],⟨areaIndex (2,3,5),true,(460467/1000000)⟩⟩, .regular ⟨.polynomial 33,[15, 407, 44],⟨areaIndex (2,3,8),true,(356691/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(356691/1000000)⟩, ⟨areaIndex (2,3,5),true,(460467/1000000)⟩, ⟨areaIndex (1,8,9),true,(58041/125000)⟩,
   ⟨areaIndex (1,4,9),true,(731541/1000000)⟩, ⟨areaIndex (1,4,7),false,(263311/500000)⟩, ⟨areaIndex (1,4,7),true,(18217/50000)⟩,
   ⟨areaIndex (1,3,8),true,(86529/200000)⟩, ⟨areaIndex (1,3,5),true,(545719/1000000)⟩, ⟨areaIndex (0,8,9),true,(427411/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(359937/1000000)⟩, ⟨areaIndex (0,3,5),true,(61699/125000)⟩, ⟨areaIndex (0,2,4),true,(244329/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 34,[410, 13, 399],⟨areaIndex (2,4,5),true,(21219/62500)⟩⟩, .regular ⟨.polynomial 35,[25, 405, 400],⟨areaIndex (3,4,5),true,(70849/200000)⟩⟩,
   .regular ⟨.polynomial 36,[401, 25, 14],⟨areaIndex (4,5,9),true,(90191/250000)⟩⟩, .regular ⟨.polynomial 37,[45],⟨areaIndex (0,1,3),false,(133703/500000)⟩⟩,
   .regular ⟨.polynomial 38,[1],⟨areaIndex (2,5,9),false,(159809/250000)⟩⟩, .support 67 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [36, 57] ⟨areaIndex (0,2,9),true,(139011/1000000)⟩,
   .support 68 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [406, 10] ⟨areaIndex (1,4,5),true,(1083/8000)⟩, .regular ⟨.polynomial 40,[5],⟨areaIndex (2,3,5),false,(129151/200000)⟩⟩,
   .regular ⟨.polynomial 40,[9],⟨areaIndex (3,4,5),false,(539533/1000000)⟩⟩, .regular ⟨.polynomial 41,[8],⟨areaIndex (2,3,4),false,(41281/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[403, 66, 19, 442, 39, 36, 13],⟨areaIndex (1,7,9),true,(17931/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[58, 56, 29, 443, 5, 424, 42],⟨areaIndex (2,7,9),true,(29041/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(29041/200000)⟩, ⟨areaIndex (1,7,9),true,(17931/100000)⟩, ⟨areaIndex (2,3,4),false,(41281/62500)⟩,
   ⟨areaIndex (3,4,5),false,(539533/1000000)⟩, ⟨areaIndex (2,3,5),false,(129151/200000)⟩, ⟨areaIndex (1,4,5),true,(1083/8000)⟩,
   ⟨areaIndex (0,2,9),true,(139011/1000000)⟩, ⟨areaIndex (2,5,9),false,(159809/250000)⟩, ⟨areaIndex (0,1,3),false,(133703/500000)⟩,
   ⟨areaIndex (4,5,9),true,(90191/250000)⟩, ⟨areaIndex (3,4,5),true,(70849/200000)⟩, ⟨areaIndex (2,4,5),true,(21219/62500)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[50, 409, 30, 37, 39, 418, 414],⟨areaIndex (3,8,9),true,(50679/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[404, 36, 21, 38, 454, 48, 436],⟨areaIndex (1,2,8),true,(263379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[66, 57, 33, 32, 56, 38, 420],⟨areaIndex (3,4,7),true,(14071/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[403, 0, 20, 30, 453, 25, 446],⟨areaIndex (0,5,7),true,(256289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[404, 40, 434, 22, 455, 58],⟨areaIndex (0,4,8),true,(9621/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[405, 41, 435, 23, 455, 27, 448],⟨areaIndex (0,5,8),true,(3367/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[22, 415, 35, 436, 47, 409, 67],⟨areaIndex (0,8,9),false,(303167/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[23, 416, 36, 437, 59, 4],⟨areaIndex (3,4,8),true,(42283/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[24, 417, 37, 438, 23, 40],⟨areaIndex (4,8,9),true,(10173/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[408, 41, 10, 26, 50, 412],⟨areaIndex (0,7,9),false,(155859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[409, 42, 11, 27, 409],⟨areaIndex (1,4,7),false,(524359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[410, 2, 25, 441, 463, 416, 50],⟨areaIndex (0,3,8),false,(561881/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(561881/1000000)⟩, ⟨areaIndex (1,4,7),false,(524359/1000000)⟩, ⟨areaIndex (0,7,9),false,(155859/500000)⟩,
   ⟨areaIndex (4,8,9),true,(10173/62500)⟩, ⟨areaIndex (3,4,8),true,(42283/250000)⟩, ⟨areaIndex (0,8,9),false,(303167/500000)⟩,
   ⟨areaIndex (0,5,8),true,(3367/25000)⟩, ⟨areaIndex (0,4,8),true,(9621/100000)⟩, ⟨areaIndex (0,5,7),true,(256289/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(14071/62500)⟩, ⟨areaIndex (1,2,8),true,(263379/1000000)⟩, ⟨areaIndex (3,8,9),true,(50679/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 38, 45, 40, 465, 464, 462],⟨areaIndex (0,1,7),true,(13731/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[20, 420, 13, 46, 25, 429, 12],⟨areaIndex (3,7,8),true,(133723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[17, 425, 430, 6, 462, 37, 56],⟨areaIndex (0,2,8),true,(7609/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[18, 426, 431, 7, 429, 47, 422],⟨areaIndex (7,8,9),true,(54873/500000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 425],⟨areaIndex (0,3,4),true,(733573/1000000)⟩⟩, .regular ⟨.polynomial 43,[426, 1],⟨areaIndex (0,4,9),true,(177399/250000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 427],⟨areaIndex (1,3,4),true,(733573/1000000)⟩⟩, .regular ⟨.polynomial 69,[4, 14, 441],⟨areaIndex (0,2,4),true,(49357/100000)⟩⟩,
   .regular ⟨.polynomial 46,[425, 464, 17],⟨areaIndex (0,4,7),false,(132149/250000)⟩⟩, .regular ⟨.polynomial 0,[465, 17, 47],⟨areaIndex (0,3,5),true,(12457/25000)⟩⟩,
   .regular ⟨.polynomial 73,[17, 52, 431],⟨areaIndex (0,4,7),true,(180077/500000)⟩⟩, .regular ⟨.polynomial 47,[21, 453, 445],⟨areaIndex (1,2,4),true,(449379/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(449379/1000000)⟩, ⟨areaIndex (0,4,7),true,(180077/500000)⟩, ⟨areaIndex (0,3,5),true,(12457/25000)⟩,
   ⟨areaIndex (0,4,7),false,(132149/250000)⟩, ⟨areaIndex (0,2,4),true,(49357/100000)⟩, ⟨areaIndex (1,3,4),true,(733573/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(177399/250000)⟩, ⟨areaIndex (0,3,4),true,(733573/1000000)⟩, ⟨areaIndex (7,8,9),true,(54873/500000)⟩,
   ⟨areaIndex (0,2,8),true,(7609/25000)⟩, ⟨areaIndex (3,7,8),true,(133723/1000000)⟩, ⟨areaIndex (0,1,7),true,(13731/125000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 77,[41, 25, 56],⟨areaIndex (1,4,9),true,(183451/250000)⟩⟩, .regular ⟨.polynomial 70,[53, 448, 22],⟨areaIndex (2,3,4),true,(449083/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[449, 26, 58],⟨areaIndex (2,4,9),true,(428359/1000000)⟩⟩, .regular ⟨.polynomial 50,[447, 27, 11],⟨areaIndex (2,8,9),true,(347951/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[481, 6, 478, 476, 36],⟨areaIndex (0,2,5),true,(133861/500000)⟩⟩, .regular ⟨.polynomial 3,[482, 4, 480, 464, 430],⟨areaIndex (0,1,9),true,(6413/62500)⟩⟩,
   .regular ⟨.polynomial 4,[6, 68, 465, 11, 429],⟨areaIndex (1,2,3),true,(137553/1000000)⟩⟩, .regular ⟨.polynomial 5,[479, 449, 14, 456, 33],⟨areaIndex (0,3,9),true,(141519/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[1, 450, 13, 457, 34],⟨areaIndex (1,3,9),true,(122657/1000000)⟩⟩, .regular ⟨.polynomial 71,[484, 25, 16, 463, 433],⟨areaIndex (0,4,8),true,(96417/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[17, 443, 0, 31, 13],⟨areaIndex (3,4,8),true,(10633/62500)⟩⟩, .regular ⟨.polynomial 80,[465, 67, 10, 444, 24],⟨areaIndex (4,8,9),true,(5121/31250)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(5121/31250)⟩, ⟨areaIndex (3,4,8),true,(10633/62500)⟩, ⟨areaIndex (0,4,8),true,(96417/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(122657/1000000)⟩, ⟨areaIndex (0,3,9),true,(141519/1000000)⟩, ⟨areaIndex (1,2,3),true,(137553/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(6413/62500)⟩, ⟨areaIndex (0,2,5),true,(133861/500000)⟩, ⟨areaIndex (2,8,9),true,(347951/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(428359/1000000)⟩, ⟨areaIndex (2,3,4),true,(449083/1000000)⟩, ⟨areaIndex (1,4,9),true,(183451/250000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 59,[41, 480, 448, 488, 53, 14, 441],⟨areaIndex (1,5,7),true,(11191/40000)⟩⟩, .regular ⟨.polynomial 10,[48, 481, 449, 485, 460, 15, 442],⟨areaIndex (2,5,7),true,(4537/25000)⟩⟩,
   .regular ⟨.polynomial 60,[447, 6, 22, 21, 2, 482, 26],⟨areaIndex (4,7,9),true,(193827/1000000)⟩⟩, .regular ⟨.polynomial 76,[483, 12, 453, 19, 7, 462, 41],⟨areaIndex (0,7,9),true,(18717/125000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 456, 449, 18, 6, 66, 43],⟨areaIndex (0,7,8),true,(87297/500000)⟩⟩, .regular ⟨.polynomial 18,[58, 457, 450, 60, 471, 67, 44],⟨areaIndex (1,7,8),true,(182549/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[22, 456, 15, 486, 48, 39, 445],⟨areaIndex (2,3,7),true,(16663/125000)⟩⟩, .regular ⟨.polynomial 19,[495, 4, 487, 18, 30, 461, 446],⟨areaIndex (1,3,7),true,(123203/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[27, 451, 462, 40, 12, 456, 447],⟨areaIndex (3,5,7),true,(5993/40000)⟩⟩, .regular ⟨.polynomial 72,[493, 456, 19, 39, 25, 461, 450],⟨areaIndex (2,5,8),true,(77731/500000)⟩⟩,
   .regular ⟨.polynomial 21,[464, 40, 28, 462, 14, 457, 451],⟨areaIndex (5,8,9),true,(108273/1000000)⟩⟩, .regular ⟨.polynomial 63,[32, 13, 469],⟨areaIndex (0,2,4),true,(493777/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(493777/1000000)⟩, ⟨areaIndex (5,8,9),true,(108273/1000000)⟩, ⟨areaIndex (2,5,8),true,(77731/500000)⟩,
   ⟨areaIndex (3,5,7),true,(5993/40000)⟩, ⟨areaIndex (1,3,7),true,(123203/1000000)⟩, ⟨areaIndex (2,3,7),true,(16663/125000)⟩,
   ⟨areaIndex (1,7,8),true,(182549/1000000)⟩, ⟨areaIndex (0,7,8),true,(87297/500000)⟩, ⟨areaIndex (0,7,9),true,(18717/125000)⟩,
   ⟨areaIndex (4,7,9),true,(193827/1000000)⟩, ⟨areaIndex (2,5,7),true,(4537/25000)⟩, ⟨areaIndex (1,5,7),true,(11191/40000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 26,[492, 44, 3],⟨areaIndex (0,3,5),true,(249557/500000)⟩⟩, .regular ⟨.polynomial 28,[15, 8, 458],⟨areaIndex (0,4,7),true,(364011/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 10, 34],⟨areaIndex (0,8,9),true,(108519/250000)⟩⟩, .regular ⟨.polynomial 64,[7, 14, 6],⟨areaIndex (1,3,5),true,(552803/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 10, 38],⟨areaIndex (1,3,8),true,(17579/40000)⟩⟩, .regular ⟨.polynomial 32,[483, 11, 462],⟨areaIndex (1,4,7),true,(368549/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[453, 55, 15],⟨areaIndex (1,4,7),false,(260343/500000)⟩⟩, .regular ⟨.polynomial 65,[1, 56, 16],⟨areaIndex (1,4,9),true,(370843/500000)⟩⟩,
   .regular ⟨.polynomial 66,[14, 57, 40],⟨areaIndex (1,8,9),true,(94321/200000)⟩⟩, .regular ⟨.polynomial 79,[14, 19, 12],⟨areaIndex (2,3,5),true,(464609/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 478, 44],⟨areaIndex (2,3,8),true,(360027/1000000)⟩⟩, .regular ⟨.polynomial 34,[481, 13, 470],⟨areaIndex (2,4,5),true,(170731/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(170731/500000)⟩, ⟨areaIndex (2,3,8),true,(360027/1000000)⟩, ⟨areaIndex (2,3,5),true,(464609/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(94321/200000)⟩, ⟨areaIndex (1,4,9),true,(370843/500000)⟩, ⟨areaIndex (1,4,7),false,(260343/500000)⟩,
   ⟨areaIndex (1,4,7),true,(368549/1000000)⟩, ⟨areaIndex (1,3,8),true,(17579/40000)⟩, ⟨areaIndex (1,3,5),true,(552803/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(108519/250000)⟩, ⟨areaIndex (0,4,7),true,(364011/1000000)⟩, ⟨areaIndex (0,3,5),true,(249557/500000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 35,[25, 476, 471],⟨areaIndex (3,4,5),true,(11129/31250)⟩⟩, .regular ⟨.polynomial 36,[472, 25, 14],⟨areaIndex (4,5,9),true,(73029/200000)⟩⟩,
   .regular ⟨.polynomial 37,[45],⟨areaIndex (0,1,3),false,(266427/1000000)⟩⟩, .regular ⟨.polynomial 38,[1],⟨areaIndex (2,5,9),false,(126971/200000)⟩⟩,
   .support 67 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [36, 57] ⟨areaIndex (0,2,9),true,(141719/1000000)⟩, .support 68 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [477, 10] ⟨areaIndex (1,4,5),true,(68497/500000)⟩,
   .regular ⟨.polynomial 40,[5],⟨areaIndex (2,3,5),false,(20121/31250)⟩⟩, .regular ⟨.polynomial 40,[9],⟨areaIndex (3,4,5),false,(535391/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[8],⟨areaIndex (2,3,4),false,(329269/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[474, 66, 19, 513, 39, 36, 13],⟨areaIndex (1,7,9),true,(181419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[58, 56, 29, 514, 5, 495, 42],⟨areaIndex (2,7,9),true,(146793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[50, 480, 30, 37, 39, 489, 485],⟨areaIndex (3,8,9),true,(3173/31250)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(3173/31250)⟩, ⟨areaIndex (2,7,9),true,(146793/1000000)⟩, ⟨areaIndex (1,7,9),true,(181419/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(329269/500000)⟩, ⟨areaIndex (3,4,5),false,(535391/1000000)⟩, ⟨areaIndex (2,3,5),false,(20121/31250)⟩,
   ⟨areaIndex (1,4,5),true,(68497/500000)⟩, ⟨areaIndex (0,2,9),true,(141719/1000000)⟩, ⟨areaIndex (2,5,9),false,(126971/200000)⟩,
   ⟨areaIndex (0,1,3),false,(266427/1000000)⟩, ⟨areaIndex (4,5,9),true,(73029/200000)⟩, ⟨areaIndex (3,4,5),true,(11129/31250)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[475, 33, 32, 22, 523, 471],⟨areaIndex (1,4,7),false,(130153/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[476, 37, 22, 39, 526, 49, 508],⟨areaIndex (1,2,8),true,(269199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[67, 58, 34, 33, 57, 39, 492],⟨areaIndex (3,4,7),true,(22799/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[475, 0, 21, 31, 525, 26, 518],⟨areaIndex (0,5,7),true,(65113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[476, 41, 506, 23, 527, 59],⟨areaIndex (0,4,8),true,(19307/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[477, 42, 507, 24, 527, 28, 520],⟨areaIndex (0,5,8),true,(27051/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[5, 487, 36, 508, 48, 481, 68],⟨areaIndex (0,8,9),false,(150411/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[6, 488, 37, 509, 60, 4],⟨areaIndex (3,4,8),true,(171769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[7, 489, 38, 510, 24, 41],⟨areaIndex (4,8,9),true,(41779/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[480, 42, 11, 27, 51, 484],⟨areaIndex (0,7,9),false,(151657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[481, 43, 12, 28, 481],⟨areaIndex (1,4,7),false,(518577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[482, 2, 26, 513, 535, 488, 51],⟨areaIndex (0,3,8),false,(27847/50000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(27847/50000)⟩, ⟨areaIndex (1,4,7),false,(518577/1000000)⟩, ⟨areaIndex (0,7,9),false,(151657/500000)⟩,
   ⟨areaIndex (4,8,9),true,(41779/250000)⟩, ⟨areaIndex (3,4,8),true,(171769/1000000)⟩, ⟨areaIndex (0,8,9),false,(150411/250000)⟩,
   ⟨areaIndex (0,5,8),true,(27051/200000)⟩, ⟨areaIndex (0,4,8),true,(19307/200000)⟩, ⟨areaIndex (0,5,7),true,(65113/250000)⟩,
   ⟨areaIndex (3,4,7),true,(22799/100000)⟩, ⟨areaIndex (1,2,8),true,(269199/1000000)⟩, ⟨areaIndex (1,4,7),false,(130153/250000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[17, 39, 46, 41, 537, 536, 534],⟨areaIndex (0,1,7),true,(109987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[21, 492, 14, 47, 26, 501, 13],⟨areaIndex (3,7,8),true,(33639/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[18, 497, 502, 6, 534, 38, 57],⟨areaIndex (0,2,8),true,(307647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[19, 498, 503, 7, 501, 48, 494],⟨areaIndex (7,8,9),true,(55257/500000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 497],⟨areaIndex (0,3,4),true,(367203/500000)⟩⟩, .regular ⟨.polynomial 43,[498, 1],⟨areaIndex (0,4,9),true,(177591/250000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 499],⟨areaIndex (1,3,4),true,(367203/500000)⟩⟩, .regular ⟨.polynomial 69,[4, 14, 513],⟨areaIndex (0,2,4),true,(248591/500000)⟩⟩,
   .regular ⟨.polynomial 46,[497, 536, 17],⟨areaIndex (0,4,7),false,(262871/500000)⟩⟩, .regular ⟨.polynomial 0,[537, 17, 48],⟨areaIndex (0,3,5),true,(503277/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[17, 53, 503],⟨areaIndex (0,4,7),true,(364129/1000000)⟩⟩, .regular ⟨.polynomial 47,[21, 525, 517],⟨areaIndex (1,2,4),true,(455199/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(455199/1000000)⟩, ⟨areaIndex (0,4,7),true,(364129/1000000)⟩, ⟨areaIndex (0,3,5),true,(503277/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(262871/500000)⟩, ⟨areaIndex (0,2,4),true,(248591/500000)⟩, ⟨areaIndex (1,3,4),true,(367203/500000)⟩,
   ⟨areaIndex (0,4,9),true,(177591/250000)⟩, ⟨areaIndex (0,3,4),true,(367203/500000)⟩, ⟨areaIndex (7,8,9),true,(55257/500000)⟩,
   ⟨areaIndex (0,2,8),true,(307647/1000000)⟩, ⟨areaIndex (3,7,8),true,(33639/250000)⟩, ⟨areaIndex (0,1,7),true,(109987/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 77,[42, 26, 57],⟨areaIndex (1,4,9),true,(148759/200000)⟩⟩, .regular ⟨.polynomial 70,[54, 520, 22],⟨areaIndex (2,3,4),true,(227147/500000)⟩⟩,
   .regular ⟨.polynomial 74,[521, 27, 59],⟨areaIndex (2,4,9),true,(21681/50000)⟩⟩, .regular ⟨.polynomial 50,[519, 28, 11],⟨areaIndex (2,8,9),true,(350307/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[553, 6, 550, 548, 37],⟨areaIndex (0,2,5),true,(5409/20000)⟩⟩, .regular ⟨.polynomial 3,[554, 4, 552, 536, 502],⟨areaIndex (0,1,9),true,(25957/250000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 69, 537, 11, 501],⟨areaIndex (1,2,3),true,(69439/500000)⟩⟩, .regular ⟨.polynomial 5,[551, 521, 14, 528, 34],⟨areaIndex (0,3,9),true,(142057/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[1, 522, 13, 529, 35],⟨areaIndex (1,3,9),true,(61663/500000)⟩⟩, .regular ⟨.polynomial 71,[556, 25, 16, 535, 505],⟨areaIndex (0,4,8),true,(96817/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[15, 515, 536, 31, 23],⟨areaIndex (3,4,8),true,(172593/1000000)⟩⟩, .regular ⟨.polynomial 80,[537, 68, 10, 516, 24],⟨areaIndex (4,8,9),true,(3363/20000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(3363/20000)⟩, ⟨areaIndex (3,4,8),true,(172593/1000000)⟩, ⟨areaIndex (0,4,8),true,(96817/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(61663/500000)⟩, ⟨areaIndex (0,3,9),true,(142057/1000000)⟩, ⟨areaIndex (1,2,3),true,(69439/500000)⟩,
   ⟨areaIndex (0,1,9),true,(25957/250000)⟩, ⟨areaIndex (0,2,5),true,(5409/20000)⟩, ⟨areaIndex (2,8,9),true,(350307/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(21681/50000)⟩, ⟨areaIndex (2,3,4),true,(227147/500000)⟩, ⟨areaIndex (1,4,9),true,(148759/200000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 59,[42, 552, 520, 560, 54, 14, 513],⟨areaIndex (1,5,7),true,(56921/200000)⟩⟩, .regular ⟨.polynomial 10,[49, 553, 521, 557, 532, 15, 514],⟨areaIndex (2,5,7),true,(45561/250000)⟩⟩,
   .regular ⟨.polynomial 60,[519, 6, 22, 21, 2, 554, 26],⟨areaIndex (4,7,9),true,(24691/125000)⟩⟩, .regular ⟨.polynomial 76,[555, 12, 525, 19, 7, 534, 42],⟨areaIndex (0,7,9),true,(151511/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 528, 521, 18, 6, 67, 44],⟨areaIndex (0,7,8),true,(88883/500000)⟩⟩, .regular ⟨.polynomial 18,[59, 529, 522, 61, 543, 68, 45],⟨areaIndex (1,7,8),true,(46517/250000)⟩⟩,
   .regular ⟨.polynomial 78,[22, 528, 15, 558, 49, 39, 517],⟨areaIndex (2,3,7),true,(135399/1000000)⟩⟩, .regular ⟨.polynomial 19,[567, 4, 559, 18, 30, 533, 518],⟨areaIndex (1,3,7),true,(62461/500000)⟩⟩,
   .regular ⟨.polynomial 20,[27, 523, 534, 40, 12, 528, 519],⟨areaIndex (3,5,7),true,(75263/500000)⟩⟩, .regular ⟨.polynomial 72,[565, 528, 19, 39, 25, 533, 522],⟨areaIndex (2,5,8),true,(39249/250000)⟩⟩,
   .regular ⟨.polynomial 21,[536, 40, 28, 534, 14, 529, 523],⟨areaIndex (5,8,9),true,(339/3125)⟩⟩, .regular ⟨.polynomial 63,[32, 13, 541],⟨areaIndex (0,2,4),true,(62183/125000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(62183/125000)⟩, ⟨areaIndex (5,8,9),true,(339/3125)⟩, ⟨areaIndex (2,5,8),true,(39249/250000)⟩,
   ⟨areaIndex (3,5,7),true,(75263/500000)⟩, ⟨areaIndex (1,3,7),true,(62461/500000)⟩, ⟨areaIndex (2,3,7),true,(135399/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(46517/250000)⟩, ⟨areaIndex (0,7,8),true,(88883/500000)⟩, ⟨areaIndex (0,7,9),true,(151511/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(24691/125000)⟩, ⟨areaIndex (2,5,7),true,(45561/250000)⟩, ⟨areaIndex (1,5,7),true,(56921/200000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 28,[14, 7, 529],⟨areaIndex (0,4,7),true,(367583/1000000)⟩⟩, .regular ⟨.polynomial 82,[45, 9, 528],⟨areaIndex (0,5,9),true,(504963/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 10, 34],⟨areaIndex (0,8,9),true,(439791/1000000)⟩⟩, .regular ⟨.polynomial 64,[7, 14, 6],⟨areaIndex (1,3,5),true,(560053/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 10, 38],⟨areaIndex (1,3,8),true,(222773/500000)⟩⟩, .regular ⟨.polynomial 32,[555, 11, 534],⟨areaIndex (1,4,7),true,(93017/250000)⟩⟩,
   .regular ⟨.polynomial 65,[525, 56, 15],⟨areaIndex (1,4,7),false,(128719/250000)⟩⟩, .regular ⟨.polynomial 65,[1, 57, 16],⟨areaIndex (1,4,9),true,(150203/200000)⟩⟩,
   .regular ⟨.polynomial 66,[14, 58, 40],⟨areaIndex (1,8,9),true,(478001/1000000)⟩⟩, .regular ⟨.polynomial 79,[14, 19, 12],⟨areaIndex (2,3,5),true,(468169/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 550, 44],⟨areaIndex (2,3,8),true,(72591/200000)⟩⟩, .regular ⟨.polynomial 34,[553, 13, 542],⟨areaIndex (2,4,5),true,(85749/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(85749/250000)⟩, ⟨areaIndex (2,3,8),true,(72591/200000)⟩, ⟨areaIndex (2,3,5),true,(468169/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(478001/1000000)⟩, ⟨areaIndex (1,4,9),true,(150203/200000)⟩, ⟨areaIndex (1,4,7),false,(128719/250000)⟩,
   ⟨areaIndex (1,4,7),true,(93017/250000)⟩, ⟨areaIndex (1,3,8),true,(222773/500000)⟩, ⟨areaIndex (1,3,5),true,(560053/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(439791/1000000)⟩, ⟨areaIndex (0,5,9),true,(504963/1000000)⟩, ⟨areaIndex (0,4,7),true,(367583/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 35,[25, 548, 543],⟨areaIndex (3,4,5),true,(358593/1000000)⟩⟩, .regular ⟨.polynomial 36,[544, 25, 14],⟨areaIndex (4,5,9),true,(36963/100000)⟩⟩,
   .regular ⟨.polynomial 37,[45],⟨areaIndex (0,1,3),false,(132797/500000)⟩⟩, .regular ⟨.polynomial 38,[1],⟨areaIndex (2,5,9),false,(63037/100000)⟩⟩,
   .support 67 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [36, 57] ⟨areaIndex (0,2,9),true,(28857/200000)⟩, .support 68 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [549, 10] ⟨areaIndex (1,4,5),true,(138579/1000000)⟩,
   .regular ⟨.polynomial 40,[5],⟨areaIndex (2,3,5),false,(641407/1000000)⟩⟩, .regular ⟨.polynomial 40,[9],⟨areaIndex (3,4,5),false,(531831/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[8],⟨areaIndex (2,3,4),false,(164251/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[546, 66, 20, 585, 39, 36, 13],⟨areaIndex (1,7,9),true,(1467/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[58, 56, 29, 586, 5, 567, 42],⟨areaIndex (2,7,9),true,(37089/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[50, 552, 30, 37, 39, 561, 557],⟨areaIndex (3,8,9),true,(101677/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(101677/1000000)⟩, ⟨areaIndex (2,7,9),true,(37089/250000)⟩, ⟨areaIndex (1,7,9),true,(1467/8000)⟩,
   ⟨areaIndex (2,3,4),false,(164251/250000)⟩, ⟨areaIndex (3,4,5),false,(531831/1000000)⟩, ⟨areaIndex (2,3,5),false,(641407/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(138579/1000000)⟩, ⟨areaIndex (0,2,9),true,(28857/200000)⟩, ⟨areaIndex (2,5,9),false,(63037/100000)⟩,
   ⟨areaIndex (0,1,3),false,(132797/500000)⟩, ⟨areaIndex (4,5,9),true,(36963/100000)⟩, ⟨areaIndex (3,4,5),true,(358593/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[547, 33, 32, 23, 595, 543],⟨areaIndex (1,4,7),false,(514589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[548, 37, 22, 39, 598, 49, 580],⟨areaIndex (1,2,8),true,(137217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[67, 58, 34, 33, 57, 39, 564],⟨areaIndex (3,4,7),true,(230861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[547, 40, 577, 22, 598, 58],⟨areaIndex (0,4,8),true,(19383/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[3, 557, 34, 578, 46, 551, 66],⟨areaIndex (0,8,9),false,(59667/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[4, 558, 35, 579, 58, 2],⟨areaIndex (3,4,8),true,(174449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[5, 559, 36, 580, 22, 39],⟨areaIndex (4,8,9),true,(171427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[550, 40, 9, 25, 601, 594, 29],⟨areaIndex (0,5,7),true,(132243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[551, 41, 10, 26, 50, 555],⟨areaIndex (0,7,9),false,(36941/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[552, 42, 11, 27, 552],⟨areaIndex (1,4,7),false,(12823/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[553, 3, 25, 584, 606, 559, 50],⟨areaIndex (0,3,8),false,(552061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[554, 4, 26, 585, 605, 598, 33],⟨areaIndex (0,5,8),true,(135863/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(135863/1000000)⟩, ⟨areaIndex (0,3,8),false,(552061/1000000)⟩, ⟨areaIndex (1,4,7),false,(12823/25000)⟩,
   ⟨areaIndex (0,7,9),false,(36941/125000)⟩, ⟨areaIndex (0,5,7),true,(132243/500000)⟩, ⟨areaIndex (4,8,9),true,(171427/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(174449/1000000)⟩, ⟨areaIndex (0,8,9),false,(59667/100000)⟩, ⟨areaIndex (0,4,8),true,(19383/200000)⟩,
   ⟨areaIndex (3,4,7),true,(230861/1000000)⟩, ⟨areaIndex (1,2,8),true,(137217/500000)⟩, ⟨areaIndex (1,4,7),false,(514589/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[17, 39, 46, 41, 609, 608, 606],⟨areaIndex (0,1,7),true,(27531/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[21, 564, 14, 47, 26, 573, 13],⟨areaIndex (3,7,8),true,(27067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[18, 569, 574, 8, 606, 38, 57],⟨areaIndex (0,2,8),true,(310333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[19, 570, 575, 9, 573, 48, 566],⟨areaIndex (7,8,9),true,(55639/500000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 569],⟨areaIndex (0,3,4),true,(147037/200000)⟩⟩, .regular ⟨.polynomial 44,[3, 570],⟨areaIndex (1,3,4),true,(147037/200000)⟩⟩,
   .regular ⟨.polynomial 69,[3, 14, 584],⟨areaIndex (0,2,4),true,(62531/125000)⟩⟩, .regular ⟨.polynomial 46,[568, 607, 16],⟨areaIndex (0,4,7),false,(522871/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[608, 12, 47],⟨areaIndex (0,3,5),true,(127003/250000)⟩⟩, .regular ⟨.polynomial 73,[17, 52, 574],⟨areaIndex (0,4,7),true,(367681/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[0, 54, 55],⟨areaIndex (0,4,9),true,(8959/12500)⟩⟩, .regular ⟨.polynomial 47,[21, 597, 589],⟨areaIndex (1,2,4),true,(230217/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(230217/500000)⟩, ⟨areaIndex (0,4,9),true,(8959/12500)⟩, ⟨areaIndex (0,4,7),true,(367681/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(127003/250000)⟩, ⟨areaIndex (0,4,7),false,(522871/1000000)⟩, ⟨areaIndex (0,2,4),true,(62531/125000)⟩,
   ⟨areaIndex (1,3,4),true,(147037/200000)⟩, ⟨areaIndex (0,3,4),true,(147037/200000)⟩, ⟨areaIndex (7,8,9),true,(55639/500000)⟩,
   ⟨areaIndex (0,2,8),true,(310333/1000000)⟩, ⟨areaIndex (3,7,8),true,(27067/200000)⟩, ⟨areaIndex (0,1,7),true,(27531/250000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 77,[42, 26, 57],⟨areaIndex (1,4,9),true,(752971/1000000)⟩⟩, .regular ⟨.polynomial 70,[54, 592, 22],⟨areaIndex (2,3,4),true,(22963/50000)⟩⟩,
   .regular ⟨.polynomial 74,[593, 27, 59],⟨areaIndex (2,4,9),true,(109721/250000)⟩⟩, .regular ⟨.polynomial 50,[591, 28, 11],⟨areaIndex (2,8,9),true,(176317/500000)⟩⟩,
   .regular ⟨.polynomial 52,[625, 7, 622, 620, 37],⟨areaIndex (0,2,5),true,(68239/250000)⟩⟩, .regular ⟨.polynomial 3,[626, 4, 624, 608, 574],⟨areaIndex (0,1,9),true,(104949/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 69, 609, 12, 573],⟨areaIndex (1,2,3),true,(70011/500000)⟩⟩, .regular ⟨.polynomial 5,[623, 593, 14, 600, 34],⟨areaIndex (0,3,9),true,(142499/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[1, 594, 14, 601, 35],⟨areaIndex (1,3,9),true,(61943/500000)⟩⟩, .regular ⟨.polynomial 71,[628, 27, 16, 607, 577],⟨areaIndex (0,4,8),true,(1519/15625)⟩⟩,
   .regular ⟨.polynomial 81,[16, 587, 608, 31, 24],⟨areaIndex (3,4,8),true,(87579/500000)⟩⟩, .regular ⟨.polynomial 80,[609, 68, 10, 588, 25],⟨areaIndex (4,8,9),true,(172339/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(172339/1000000)⟩, ⟨areaIndex (3,4,8),true,(87579/500000)⟩, ⟨areaIndex (0,4,8),true,(1519/15625)⟩,
   ⟨areaIndex (1,3,9),true,(61943/500000)⟩, ⟨areaIndex (0,3,9),true,(142499/1000000)⟩, ⟨areaIndex (1,2,3),true,(70011/500000)⟩,
   ⟨areaIndex (0,1,9),true,(104949/1000000)⟩, ⟨areaIndex (0,2,5),true,(68239/250000)⟩, ⟨areaIndex (2,8,9),true,(176317/500000)⟩,
   ⟨areaIndex (2,4,9),true,(109721/250000)⟩, ⟨areaIndex (2,3,4),true,(22963/50000)⟩, ⟨areaIndex (1,4,9),true,(752971/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 59,[42, 624, 592, 632, 54, 15, 585],⟨areaIndex (1,5,7),true,(288951/1000000)⟩⟩, .regular ⟨.polynomial 10,[49, 625, 593, 629, 604, 16, 586],⟨areaIndex (2,5,7),true,(182933/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[591, 6, 22, 21, 2, 626, 27],⟨areaIndex (4,7,9),true,(201227/1000000)⟩⟩, .regular ⟨.polynomial 76,[627, 12, 597, 20, 7, 606, 42],⟨areaIndex (0,7,9),true,(76553/500000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 600, 593, 19, 6, 67, 44],⟨areaIndex (0,7,8),true,(36129/200000)⟩⟩, .regular ⟨.polynomial 18,[59, 601, 594, 61, 615, 68, 45],⟨areaIndex (1,7,8),true,(189319/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[23, 600, 15, 630, 49, 39, 589],⟨areaIndex (2,3,7),true,(137419/1000000)⟩⟩, .regular ⟨.polynomial 19,[639, 4, 631, 18, 30, 605, 590],⟨areaIndex (1,3,7),true,(63277/500000)⟩⟩,
   .regular ⟨.polynomial 20,[27, 595, 606, 36, 12, 600, 591],⟨areaIndex (3,5,7),true,(18897/125000)⟩⟩, .regular ⟨.polynomial 72,[637, 600, 19, 33, 26, 605, 594],⟨areaIndex (2,5,8),true,(19807/125000)⟩⟩,
   .regular ⟨.polynomial 21,[608, 34, 23, 606, 14, 601, 595],⟨areaIndex (5,8,9),true,(109293/1000000)⟩⟩, .regular ⟨.polynomial 63,[32, 13, 613],⟨areaIndex (0,2,4),true,(500549/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(500549/1000000)⟩, ⟨areaIndex (5,8,9),true,(109293/1000000)⟩, ⟨areaIndex (2,5,8),true,(19807/125000)⟩,
   ⟨areaIndex (3,5,7),true,(18897/125000)⟩, ⟨areaIndex (1,3,7),true,(63277/500000)⟩, ⟨areaIndex (2,3,7),true,(137419/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(189319/1000000)⟩, ⟨areaIndex (0,7,8),true,(36129/200000)⟩, ⟨areaIndex (0,7,9),true,(76553/500000)⟩,
   ⟨areaIndex (4,7,9),true,(201227/1000000)⟩, ⟨areaIndex (2,5,7),true,(182933/1000000)⟩, ⟨areaIndex (1,5,7),true,(288951/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 28,[14, 7, 601],⟨areaIndex (0,4,7),true,(370861/1000000)⟩⟩, .regular ⟨.polynomial 82,[41, 9, 600],⟨areaIndex (0,5,9),true,(7978/15625)⟩⟩,
   .regular ⟨.polynomial 29,[9, 10, 34],⟨areaIndex (0,8,9),true,(445029/1000000)⟩⟩, .regular ⟨.polynomial 64,[7, 14, 6],⟨areaIndex (1,3,5),true,(566681/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 10, 38],⟨areaIndex (1,3,8),true,(56401/125000)⟩⟩, .regular ⟨.polynomial 32,[627, 11, 606],⟨areaIndex (1,4,7),true,(375319/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 56, 15],⟨areaIndex (1,4,9),true,(759921/1000000)⟩⟩, .regular ⟨.polynomial 66,[13, 57, 39],⟨areaIndex (1,8,9),true,(120993/250000)⟩⟩,
   .regular ⟨.polynomial 79,[13, 18, 11],⟨areaIndex (2,3,5),true,(58941/125000)⟩⟩, .regular ⟨.polynomial 33,[14, 621, 43],⟨areaIndex (2,3,8),true,(182877/500000)⟩⟩,
   .regular ⟨.polynomial 34,[624, 12, 613],⟨areaIndex (2,4,5),true,(43057/125000)⟩⟩, .regular ⟨.polynomial 35,[24, 619, 614],⟨areaIndex (3,4,5),true,(180579/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(180579/500000)⟩, ⟨areaIndex (2,4,5),true,(43057/125000)⟩, ⟨areaIndex (2,3,8),true,(182877/500000)⟩,
   ⟨areaIndex (2,3,5),true,(58941/125000)⟩, ⟨areaIndex (1,8,9),true,(120993/250000)⟩, ⟨areaIndex (1,4,9),true,(759921/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(375319/1000000)⟩, ⟨areaIndex (1,3,8),true,(56401/125000)⟩, ⟨areaIndex (1,3,5),true,(566681/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(445029/1000000)⟩, ⟨areaIndex (0,5,9),true,(7978/15625)⟩, ⟨areaIndex (0,4,7),true,(370861/1000000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 36,[615, 24, 13],⟨areaIndex (4,5,9),true,(46829/125000)⟩⟩, .regular ⟨.polynomial 38,[0],⟨areaIndex (2,5,9),false,(78171/125000)⟩⟩,
   .support 67 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [34, 57] ⟨areaIndex (0,2,9),true,(73479/500000)⟩, .regular ⟨.polynomial 40,[3],⟨areaIndex (2,3,5),false,(319421/500000)⟩⟩,
   .regular ⟨.polynomial 40,[7],⟨areaIndex (3,4,5),false,(66059/125000)⟩⟩, .regular ⟨.polynomial 41,[6],⟨areaIndex (2,3,4),false,(81943/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[615, 63, 17, 654, 36, 33, 11],⟨areaIndex (1,7,9),true,(185181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[56, 53, 26, 655, 4, 636, 39],⟨areaIndex (2,7,9),true,(29993/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[48, 621, 27, 34, 36, 630, 626],⟨areaIndex (3,8,9),true,(25451/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[616, 30, 29, 20, 664, 612],⟨areaIndex (1,4,7),false,(31797/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[617, 34, 19, 36, 667, 46, 649],⟨areaIndex (1,2,8),true,(17453/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[66, 55, 31, 30, 54, 36, 633],⟨areaIndex (3,4,7),true,(29231/125000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(29231/125000)⟩, ⟨areaIndex (1,2,8),true,(17453/62500)⟩, ⟨areaIndex (1,4,7),false,(31797/62500)⟩,
   ⟨areaIndex (3,8,9),true,(25451/250000)⟩, ⟨areaIndex (2,7,9),true,(29993/200000)⟩, ⟨areaIndex (1,7,9),true,(185181/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(81943/125000)⟩, ⟨areaIndex (3,4,5),false,(66059/125000)⟩, ⟨areaIndex (2,3,5),false,(319421/500000)⟩,
   ⟨areaIndex (0,2,9),true,(73479/500000)⟩, ⟨areaIndex (2,5,9),false,(78171/125000)⟩, ⟨areaIndex (4,5,9),true,(46829/125000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[616, 37, 646, 19, 667, 55],⟨areaIndex (0,4,8),true,(97301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[3, 626, 31, 647, 43, 620, 64],⟨areaIndex (0,8,9),false,(118363/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[4, 627, 32, 648, 56, 2],⟨areaIndex (3,4,8),true,(177139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[5, 628, 33, 649, 20, 36],⟨areaIndex (4,8,9),true,(87849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[619, 37, 9, 22, 670, 663, 26],⟨areaIndex (0,5,7),true,(67087/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[620, 38, 10, 23, 620],⟨areaIndex (1,4,7),false,(101483/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,4,9, false⟩,[621, 39, 11, 24, 621],⟨areaIndex (4,7,9),false,(333323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[622, 3, 23, 653, 675, 628, 47],⟨areaIndex (0,3,8),false,(136809/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 35, 42, 37, 677, 676, 674],⟨areaIndex (0,1,7),true,(110257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[19, 632, 13, 43, 23, 641, 12],⟨areaIndex (3,7,8),true,(136137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[17, 637, 642, 7, 674, 34, 53],⟨areaIndex (0,2,8),true,(312301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[18, 638, 643, 8, 641, 44, 634],⟨areaIndex (7,8,9),true,(22409/200000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(22409/200000)⟩, ⟨areaIndex (0,2,8),true,(312301/1000000)⟩, ⟨areaIndex (3,7,8),true,(136137/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(110257/1000000)⟩, ⟨areaIndex (0,3,8),false,(136809/250000)⟩, ⟨areaIndex (4,7,9),false,(333323/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(101483/200000)⟩, ⟨areaIndex (0,5,7),true,(67087/250000)⟩, ⟨areaIndex (4,8,9),true,(87849/500000)⟩,
   ⟨areaIndex (3,4,8),true,(177139/1000000)⟩, ⟨areaIndex (0,8,9),false,(118363/200000)⟩, ⟨areaIndex (0,4,8),true,(97301/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 42,[2, 637],⟨areaIndex (0,3,4),true,(735987/1000000)⟩⟩, .regular ⟨.polynomial 44,[3, 638],⟨areaIndex (1,3,4),true,(735987/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[3, 13, 652],⟨areaIndex (0,2,4),true,(251301/500000)⟩⟩, .regular ⟨.polynomial 0,[675, 10, 42],⟨areaIndex (0,3,5),true,(128131/250000)⟩⟩,
   .regular ⟨.polynomial 73,[15, 47, 641],⟨areaIndex (0,4,7),true,(185473/500000)⟩⟩, .regular ⟨.polynomial 47,[18, 663, 655],⟨areaIndex (1,2,4),true,(14539/31250)⟩⟩,
   .regular ⟨.polynomial 77,[36, 23, 51],⟨areaIndex (1,4,9),true,(761727/1000000)⟩⟩, .regular ⟨.polynomial 74,[658, 23, 52],⟨areaIndex (2,4,9),true,(13881/31250)⟩⟩,
   .regular ⟨.polynomial 84,[647, 16, 45],⟨areaIndex (4,5,9),true,(377991/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 60, 672, 7, 636],⟨areaIndex (1,2,3),true,(70531/500000)⟩⟩,
   .regular ⟨.polynomial 5,[686, 656, 9, 663, 28],⟨areaIndex (0,3,9),true,(14293/100000)⟩⟩, .regular ⟨.polynomial 54,[1, 657, 9, 664, 29],⟨areaIndex (1,3,9),true,(15553/125000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(15553/125000)⟩, ⟨areaIndex (0,3,9),true,(14293/100000)⟩, ⟨areaIndex (1,2,3),true,(70531/500000)⟩,
   ⟨areaIndex (4,5,9),true,(377991/1000000)⟩, ⟨areaIndex (2,4,9),true,(13881/31250)⟩, ⟨areaIndex (1,4,9),true,(761727/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(14539/31250)⟩, ⟨areaIndex (0,4,7),true,(185473/500000)⟩, ⟨areaIndex (0,3,5),true,(128131/250000)⟩,
   ⟨areaIndex (0,2,4),true,(251301/500000)⟩, ⟨areaIndex (1,3,4),true,(735987/1000000)⟩, ⟨areaIndex (0,3,4),true,(735987/1000000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 71,[691, 21, 11, 670, 640],⟨areaIndex (0,4,8),true,(97619/1000000)⟩⟩, .regular ⟨.polynomial 81,[11, 650, 671, 25, 19],⟨areaIndex (3,4,8),true,(177753/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[672, 59, 7, 651, 20],⟨areaIndex (4,8,9),true,(44123/250000)⟩⟩, .regular ⟨.polynomial 85,[661, 650, 657, 6, 20],⟨areaIndex (3,5,9),true,(13141/100000)⟩⟩,
   .regular ⟨.polynomial 10,[41, 688, 656, 692, 667, 12, 649],⟨areaIndex (2,5,7),true,(183589/1000000)⟩⟩, .regular ⟨.polynomial 60,[654, 6, 17, 16, 2, 689, 21],⟨areaIndex (4,7,9),true,(8199/40000)⟩⟩,
   .regular ⟨.polynomial 76,[690, 10, 660, 15, 7, 669, 36],⟨areaIndex (0,7,9),true,(30919/200000)⟩⟩, .regular ⟨.polynomial 16,[14, 663, 656, 15, 6, 58, 38],⟨areaIndex (0,7,8),true,(183397/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 664, 657, 52, 678, 59, 39],⟨areaIndex (1,7,8),true,(24047/125000)⟩⟩, .regular ⟨.polynomial 78,[18, 663, 13, 693, 42, 33, 652],⟨areaIndex (2,3,7),true,(69717/500000)⟩⟩,
   .regular ⟨.polynomial 19,[702, 4, 694, 15, 25, 668, 653],⟨areaIndex (1,3,7),true,(2563/20000)⟩⟩, .regular ⟨.polynomial 20,[22, 658, 669, 30, 12, 663, 654],⟨areaIndex (3,5,7),true,(151807/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(151807/1000000)⟩, ⟨areaIndex (1,3,7),true,(2563/20000)⟩, ⟨areaIndex (2,3,7),true,(69717/500000)⟩,
   ⟨areaIndex (1,7,8),true,(24047/125000)⟩, ⟨areaIndex (0,7,8),true,(183397/1000000)⟩, ⟨areaIndex (0,7,9),true,(30919/200000)⟩,
   ⟨areaIndex (4,7,9),true,(8199/40000)⟩, ⟨areaIndex (2,5,7),true,(183589/1000000)⟩, ⟨areaIndex (3,5,9),true,(13141/100000)⟩,
   ⟨areaIndex (4,8,9),true,(44123/250000)⟩, ⟨areaIndex (3,4,8),true,(177753/1000000)⟩, ⟨areaIndex (0,4,8),true,(97619/1000000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 28,[11, 4, 661],⟨areaIndex (0,4,7),true,(5844/15625)⟩⟩, .regular ⟨.polynomial 86,[0, 6, 7],⟨areaIndex (0,4,9),true,(366793/500000)⟩⟩,
   .regular ⟨.polynomial 82,[33, 7, 661],⟨areaIndex (0,5,9),true,(515943/1000000)⟩⟩, .regular ⟨.polynomial 87,[4, 57, 39],⟨areaIndex (1,3,4),true,(737317/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[686, 7, 665],⟨areaIndex (1,4,7),true,(47297/125000)⟩⟩, .regular ⟨.polynomial 65,[0, 46, 11],⟨areaIndex (1,4,9),true,(192133/250000)⟩⟩,
   .regular ⟨.polynomial 88,[13, 46, 665],⟨areaIndex (2,5,9),true,(213277/500000)⟩⟩, .regular ⟨.polynomial 35,[17, 675, 670],⟨areaIndex (3,4,5),true,(363753/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[31],⟨areaIndex (0,1,3),false,(264013/1000000)⟩⟩, .regular ⟨.polynomial 89,[5],⟨areaIndex (0,1,4),false,(262683/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[2],⟨areaIndex (2,3,5),false,(636247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[666, 17, 16, 10, 714, 662],⟨areaIndex (1,4,7),false,(502967/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(502967/1000000)⟩, ⟨areaIndex (2,3,5),false,(636247/1000000)⟩, ⟨areaIndex (0,1,4),false,(262683/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(264013/1000000)⟩, ⟨areaIndex (3,4,5),true,(363753/1000000)⟩, ⟨areaIndex (2,5,9),true,(213277/500000)⟩,
   ⟨areaIndex (1,4,9),true,(192133/250000)⟩, ⟨areaIndex (1,4,7),true,(47297/125000)⟩, ⟨areaIndex (1,3,4),true,(737317/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(515943/1000000)⟩, ⟨areaIndex (0,4,9),true,(366793/500000)⟩, ⟨areaIndex (0,4,7),true,(5844/15625)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[46, 36, 17, 16, 35, 22, 682],⟨areaIndex (3,4,7),true,(29609/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[1, 674, 16, 695, 9, 0],⟨areaIndex (3,4,8),true,(18013/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[2, 675, 17, 696, 8, 20],⟨areaIndex (4,8,9),true,(45001/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(45001/250000)⟩, ⟨areaIndex (3,4,8),true,(18013/100000)⟩, ⟨areaIndex (3,4,7),true,(29609/125000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(264013/1000000)⟩, ⟨areaIndex (0,1,4),false,(262683/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(735987/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(14293/100000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(5844/15625)⟩,
   ⟨areaIndex (0,4,9),true,(366793/500000)⟩, ⟨areaIndex (0,5,9),true,(515943/1000000)⟩, ⟨areaIndex (1,2,4),true,(14539/31250)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(737317/1000000)⟩, ⟨areaIndex (1,3,9),true,(15553/125000)⟩,
   ⟨areaIndex (1,4,7),true,(47297/125000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(192133/250000)⟩,
   ⟨areaIndex (2,3,5),false,(636247/1000000)⟩, ⟨areaIndex (2,3,7),true,(69717/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(213277/500000)⟩, ⟨areaIndex (3,4,5),true,(363753/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(29609/125000)⟩, ⟨areaIndex (3,4,8),true,(18013/100000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(151807/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(13141/100000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(8199/40000)⟩,
   ⟨areaIndex (4,8,9),true,(45001/250000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  have hb56 := replayFast_sound hs hx hr hb55 steps55_checked
  have hsub : exported.all (state55.contains) = true := by decide +kernel
  intro e he
  exact hb56 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmpmmpStage0
