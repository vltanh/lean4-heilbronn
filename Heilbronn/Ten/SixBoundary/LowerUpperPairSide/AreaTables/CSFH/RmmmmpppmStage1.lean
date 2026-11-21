module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmmmmpppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpppmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((49509/200000),(7689/10000)), ((24719/200000),(201211/500000)), ((215601/500000),(440711/500000)), ((632903/1000000),(907/1000)), ((188099/500000),(415699/500000)), ((632903/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((493153/1000000),(852687/1000000)), ((157859/1000000),(141119/250000)), ((89263/500000),(302197/500000)), ((339777/1000000),(189843/250000)), ((71/100),(1)), ((122711/1000000),(114741/200000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(30017703491/50000000000)⟩, ⟨areaIndex (2,3,9),false,(223051007311/500000000000)⟩, ⟨areaIndex (2,3,5),false,(479949107/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(154671657/250000000)⟩, ⟨areaIndex (1,3,5),false,(197701133/200000000)⟩, ⟨areaIndex (1,2,3),false,(687349089/1000000000)⟩,
   ⟨areaIndex (0,3,9),false,(784289/1000000)⟩, ⟨areaIndex (0,2,9),false,(68473152561/100000000000)⟩, ⟨areaIndex (0,2,3),false,(4453121891/5000000000)⟩,
   ⟨areaIndex (0,1,4),false,(457663529/625000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(188099/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(283468196509/1000000000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(632903/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(581419681/5000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(972273561/2500000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (30017703491/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (223051007311/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (479949107/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (154671657/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197701133/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (687349089/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (784289/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (68473152561/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (4453121891/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (457663529/625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (188099/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (283468196509/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (632903/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (581419681/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (972273561/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 3 2 5 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 9 2 3 4 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 1 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 7 1 2 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 8 0 1 2 3

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 5 7 0 2 3 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 1 2 3 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,1,7,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,7,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,2,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,9) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,8,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (2,3,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (4,5,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 0 3 1 4 8 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 5 1 3 4 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 4 8 1 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 8 0 2 3 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,1,3,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,2,4,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,3,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,4,8,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,4,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,4,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .fan (0,4,7) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (2,4,5) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 8 2 3 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 1 8 2 3 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 3 0 4 7 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,1,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,1,9) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 52, 27],⟨areaIndex (0,3,7),false,(5637/8000)⟩⟩, .regular ⟨.polynomial 1,[9, 49, 27],⟨areaIndex (0,2,8),false,(4149/8000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 29, 24],⟨areaIndex (3,5,7),false,(773899/1000000)⟩⟩, .regular ⟨.polynomial 3,[63, 38, 61, 41, 13],⟨areaIndex (1,2,5),true,(102861/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 33, 58, 42, 12],⟨areaIndex (1,2,4),true,(37741/250000)⟩⟩, .regular ⟨.polynomial 5,[60, 28, 59, 32, 8],⟨areaIndex (0,2,7),true,(162781/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 29, 33, 30, 9],⟨areaIndex (2,5,7),true,(16087/100000)⟩⟩, .regular ⟨.polynomial 7,[55, 26, 46, 33, 5],⟨areaIndex (3,8,9),true,(5003/50000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 56, 20, 63, 29, 58, 7],⟨areaIndex (2,5,8),true,(7819/62500)⟩⟩, .regular ⟨.polynomial 9,[38, 49, 32, 56, 36, 53, 16],⟨areaIndex (3,4,7),true,(113681/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 64, 50, 5, 66, 33, 10],⟨areaIndex (0,1,7),true,(2537/20000)⟩⟩, .regular ⟨.polynomial 11,[49, 25, 46, 34, 7, 1, 13],⟨areaIndex (1,4,7),true,(154593/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(154593/1000000)⟩, ⟨areaIndex (0,1,7),true,(2537/20000)⟩, ⟨areaIndex (3,4,7),true,(113681/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(7819/62500)⟩, ⟨areaIndex (3,8,9),true,(5003/50000)⟩, ⟨areaIndex (2,5,7),true,(16087/100000)⟩,
   ⟨areaIndex (0,2,7),true,(162781/1000000)⟩, ⟨areaIndex (1,2,4),true,(37741/250000)⟩, ⟨areaIndex (1,2,5),true,(102861/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(773899/1000000)⟩, ⟨areaIndex (0,2,8),false,(4149/8000)⟩, ⟨areaIndex (0,3,7),false,(5637/8000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[72, 29, 50, 57, 67, 43, 22],⟨areaIndex (2,4,8),true,(120243/1000000)⟩⟩, .regular ⟨.polynomial 13,[68, 25, 39, 56, 61, 6, 10],⟨areaIndex (0,2,8),true,(136257/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 26, 49, 35, 10, 29, 16],⟨areaIndex (1,7,8),true,(19663/200000)⟩⟩, .regular ⟨.polynomial 15,[4, 55, 45],⟨areaIndex (0,1,9),true,(6257/20000)⟩⟩,
   .regular ⟨.polynomial 16,[64, 55, 8],⟨areaIndex (0,3,9),true,(14303/50000)⟩⟩, .regular ⟨.polynomial 17,[5, 47, 30],⟨areaIndex (1,4,9),true,(340593/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 48, 29],⟨areaIndex (1,8,9),true,(56863/200000)⟩⟩, .regular ⟨.polynomial 19,[46, 42, 9],⟨areaIndex (2,3,4),true,(299681/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[58],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 21,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 21,[50],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,5),false,(700319/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(700319/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,3,4),true,(299681/1000000)⟩, ⟨areaIndex (1,8,9),true,(56863/200000)⟩,
   ⟨areaIndex (1,4,9),true,(340593/1000000)⟩, ⟨areaIndex (0,3,9),true,(14303/50000)⟩, ⟨areaIndex (0,1,9),true,(6257/20000)⟩,
   ⟨areaIndex (1,7,8),true,(19663/200000)⟩, ⟨areaIndex (0,2,8),true,(136257/1000000)⟩, ⟨areaIndex (2,4,8),true,(120243/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[33, 55, 69, 81, 79, 62, 4],⟨areaIndex (2,3,8),true,(334333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[34, 56, 70, 82, 19, 62, 48],⟨areaIndex (2,7,8),true,(50931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[35, 57, 71, 83, 75, 60, 16],⟨areaIndex (3,7,8),true,(119249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[36, 58, 72, 84, 10, 60, 43],⟨areaIndex (3,8,9),true,(70571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[36, 3, 76, 14, 78, 56],⟨areaIndex (3,5,8),true,(107379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[37, 4, 77, 15, 75, 53, 47],⟨areaIndex (4,5,8),true,(122571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[37, 50, 70, 24, 81, 10, 46],⟨areaIndex (3,4,7),true,(124233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[37, 3, 70, 79, 38, 32],⟨areaIndex (2,8,9),false,(575241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[37, 59, 66, 69, 63, 19, 49],⟨areaIndex (4,7,8),true,(48343/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[36, 2, 56, 60, 41, 84],⟨areaIndex (0,3,7),false,(605391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[37, 3, 57, 61, 13, 69, 66],⟨areaIndex (1,5,7),true,(332869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[38, 4, 58, 62, 13, 53],⟨areaIndex (3,5,7),false,(620343/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(620343/1000000)⟩, ⟨areaIndex (1,5,7),true,(332869/1000000)⟩, ⟨areaIndex (0,3,7),false,(605391/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(48343/500000)⟩, ⟨areaIndex (2,8,9),false,(575241/1000000)⟩, ⟨areaIndex (3,4,7),true,(124233/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(122571/1000000)⟩, ⟨areaIndex (3,5,8),true,(107379/1000000)⟩, ⟨areaIndex (3,8,9),true,(70571/500000)⟩,
   ⟨areaIndex (3,7,8),true,(119249/1000000)⟩, ⟨areaIndex (2,7,8),true,(50931/500000)⟩, ⟨areaIndex (2,3,8),true,(334333/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[39, 5, 59, 63, 12, 13],⟨areaIndex (4,5,7),false,(21431/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[15, 8, 28, 12, 75, 16],⟨areaIndex (1,2,8),true,(70663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[38, 51, 58, 61, 98, 97, 22],⟨areaIndex (0,1,7),true,(155869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[39, 52, 59, 62, 1, 70, 20],⟨areaIndex (1,7,8),true,(65061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 51, 60, 14, 20, 57, 56],⟨areaIndex (3,4,7),true,(63207/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[5, 53, 14, 12, 96, 94, 35],⟨areaIndex (0,2,8),true,(97589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[6, 54, 15, 13, 80, 21, 79],⟨areaIndex (1,2,8),true,(156639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[6, 55, 10, 13, 102, 101, 4],⟨areaIndex (0,1,8),true,(34917/250000)⟩⟩,
   .regular ⟨.polynomial 23,[85, 18],⟨areaIndex (0,2,3),true,(43857/62500)⟩⟩, .regular ⟨.polynomial 24,[19, 57],⟨areaIndex (2,3,5),true,(43857/62500)⟩⟩,
   .regular ⟨.polynomial 25,[2, 91, 77],⟨areaIndex (0,1,4),true,(81417/250000)⟩⟩, .regular ⟨.polynomial 26,[5, 92, 34],⟨areaIndex (0,2,4),true,(408421/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(408421/1000000)⟩, ⟨areaIndex (0,1,4),true,(81417/250000)⟩, ⟨areaIndex (2,3,5),true,(43857/62500)⟩,
   ⟨areaIndex (0,2,3),true,(43857/62500)⟩, ⟨areaIndex (0,1,8),true,(34917/250000)⟩, ⟨areaIndex (1,2,8),true,(156639/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(97589/500000)⟩, ⟨areaIndex (3,4,7),true,(63207/500000)⟩, ⟨areaIndex (1,7,8),true,(65061/500000)⟩,
   ⟨areaIndex (0,1,7),true,(155869/1000000)⟩, ⟨areaIndex (1,2,8),true,(70663/500000)⟩, ⟨areaIndex (4,5,7),false,(21431/40000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[96, 87, 20],⟨areaIndex (0,3,9),true,(163571/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 79, 60],⟨areaIndex (1,8,9),true,(158061/500000)⟩⟩,
   .regular ⟨.polynomial 29,[77, 73, 9],⟨areaIndex (2,3,4),true,(156207/500000)⟩⟩, .regular ⟨.polynomial 30,[21, 18, 63],⟨areaIndex (4,5,7),true,(312257/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 75, 4, 79, 55],⟨areaIndex (0,2,7),true,(166873/1000000)⟩⟩, .regular ⟨.polynomial 6,[7, 76, 80, 77, 56],⟨areaIndex (2,5,7),true,(162029/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[104, 29, 102, 8, 62],⟨areaIndex (3,5,8),true,(13523/125000)⟩⟩, .regular ⟨.polynomial 32,[93, 73, 90, 4, 33],⟨areaIndex (1,3,4),true,(246609/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[109, 74, 102, 10, 32],⟨areaIndex (0,3,5),true,(21107/200000)⟩⟩, .regular ⟨.polynomial 34,[92, 69, 22, 2, 21],⟨areaIndex (1,5,8),true,(152933/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[89, 9, 8, 109, 40, 106, 68],⟨areaIndex (4,8,9),true,(23981/200000)⟩⟩, .regular ⟨.polynomial 8,[5, 107, 71, 14, 33, 2, 25],⟨areaIndex (2,5,8),true,(37611/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(37611/250000)⟩, ⟨areaIndex (4,8,9),true,(23981/200000)⟩, ⟨areaIndex (1,5,8),true,(152933/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(21107/200000)⟩, ⟨areaIndex (1,3,4),true,(246609/1000000)⟩, ⟨areaIndex (3,5,8),true,(13523/125000)⟩,
   ⟨areaIndex (2,5,7),true,(162029/1000000)⟩, ⟨areaIndex (0,2,7),true,(166873/1000000)⟩, ⟨areaIndex (4,5,7),true,(312257/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(156207/500000)⟩, ⟨areaIndex (1,8,9),true,(158061/500000)⟩, ⟨areaIndex (0,3,9),true,(163571/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[4, 0, 77, 39, 91, 14, 36],⟨areaIndex (1,3,8),true,(45803/250000)⟩⟩, .regular ⟨.polynomial 11,[99, 9, 96, 84, 40, 20, 39],⟨areaIndex (1,4,7),true,(199833/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[100, 32, 16, 93, 41, 79, 66],⟨areaIndex (2,4,8),true,(126861/1000000)⟩⟩, .regular ⟨.polynomial 38,[18, 75, 6, 37, 116, 36, 41],⟨areaIndex (0,7,8),true,(9603/100000)⟩⟩,
   .regular ⟨.polynomial 14,[102, 76, 99, 38, 43, 37, 42],⟨areaIndex (1,7,8),true,(8523/62500)⟩⟩, .regular ⟨.polynomial 39,[21, 113, 4],⟨areaIndex (0,1,3),true,(10397/25000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 111, 3],⟨areaIndex (0,2,4),true,(415039/1000000)⟩⟩, .regular ⟨.polynomial 41,[115, 3, 40],⟨areaIndex (0,3,7),true,(308279/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[113, 107, 9],⟨areaIndex (0,4,9),true,(61181/200000)⟩⟩, .regular ⟨.polynomial 43,[100, 11, 39],⟨areaIndex (1,4,5),true,(46063/125000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 100, 83],⟨areaIndex (1,4,9),true,(385833/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 101, 82],⟨areaIndex (1,8,9),true,(5037/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(5037/15625)⟩, ⟨areaIndex (1,4,9),true,(385833/1000000)⟩, ⟨areaIndex (1,4,5),true,(46063/125000)⟩,
   ⟨areaIndex (0,4,9),true,(61181/200000)⟩, ⟨areaIndex (0,3,7),true,(308279/1000000)⟩, ⟨areaIndex (0,2,4),true,(415039/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(10397/25000)⟩, ⟨areaIndex (1,7,8),true,(8523/62500)⟩, ⟨areaIndex (0,7,8),true,(9603/100000)⟩,
   ⟨areaIndex (2,4,8),true,(126861/1000000)⟩, ⟨areaIndex (1,4,7),true,(199833/1000000)⟩, ⟨areaIndex (1,3,8),true,(45803/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[9, 12, 42],⟨areaIndex (2,4,5),true,(99969/250000)⟩⟩, .regular ⟨.polynomial 45,[0],⟨areaIndex (2,4,9),false,(150031/250000)⟩⟩,
   .regular ⟨.polynomial 22,[23],⟨areaIndex (2,4,5),false,(343793/500000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(150031/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[85, 107, 121, 32, 31, 114, 25],⟨areaIndex (2,3,8),true,(339059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[86, 108, 122, 33, 24, 114, 100],⟨areaIndex (2,7,8),true,(51191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[87, 109, 123, 34, 10, 112, 37],⟨areaIndex (3,7,8),true,(63357/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[88, 110, 124, 35, 30, 112, 95],⟨areaIndex (3,8,9),true,(146359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[88, 3, 128, 38, 87, 81],⟨areaIndex (2,8,9),false,(560937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[89, 4, 129, 39, 24, 35],⟨areaIndex (3,5,8),true,(2269/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[48, 3, 18, 130, 128, 100, 30],⟨areaIndex (4,5,8),true,(63341/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[88, 110, 117, 120, 114, 20, 100],⟨areaIndex (4,7,8),true,(97581/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(97581/1000000)⟩, ⟨areaIndex (4,5,8),true,(63341/500000)⟩, ⟨areaIndex (3,5,8),true,(2269/20000)⟩,
   ⟨areaIndex (2,8,9),false,(560937/1000000)⟩, ⟨areaIndex (3,8,9),true,(146359/1000000)⟩, ⟨areaIndex (3,7,8),true,(63357/500000)⟩,
   ⟨areaIndex (2,7,8),true,(51191/500000)⟩, ⟨areaIndex (2,3,8),true,(339059/1000000)⟩, ⟨areaIndex (2,3,4),false,(150031/250000)⟩,
   ⟨areaIndex (2,4,5),false,(343793/500000)⟩, ⟨areaIndex (2,4,9),false,(150031/250000)⟩, ⟨areaIndex (2,4,5),true,(99969/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 43, 107, 111, 144, 18, 37],⟨areaIndex (0,1,7),true,(44773/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 44, 108, 112, 40, 18],⟨areaIndex (0,2,7),true,(8653/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 45, 109, 113, 94, 137],⟨areaIndex (0,3,7),false,(74571/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 46, 110, 114, 66, 122, 17],⟨areaIndex (1,5,7),true,(347713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 47, 111, 115, 66, 106],⟨areaIndex (3,5,7),false,(611477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[15, 102, 109, 112, 46, 120, 17],⟨areaIndex (1,7,8),true,(69203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 101, 110, 12, 39, 107, 106],⟨areaIndex (3,4,7),true,(129377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 103, 12, 9, 25, 149, 6],⟨areaIndex (0,1,8),true,(494/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 104, 13, 10, 47, 145, 6],⟨areaIndex (0,2,8),true,(200433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 105, 14, 11, 131, 72, 130],⟨areaIndex (1,2,8),true,(19979/125000)⟩⟩,
   .regular ⟨.polynomial 23,[30, 16],⟨areaIndex (0,2,3),true,(352631/500000)⟩⟩, .regular ⟨.polynomial 24,[17, 107],⟨areaIndex (2,3,5),true,(87779/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(87779/125000)⟩, ⟨areaIndex (0,2,3),true,(352631/500000)⟩, ⟨areaIndex (1,2,8),true,(19979/125000)⟩,
   ⟨areaIndex (0,2,8),true,(200433/1000000)⟩, ⟨areaIndex (0,1,8),true,(494/3125)⟩, ⟨areaIndex (3,4,7),true,(129377/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(69203/500000)⟩, ⟨areaIndex (3,5,7),false,(611477/1000000)⟩, ⟨areaIndex (1,5,7),true,(347713/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(74571/125000)⟩, ⟨areaIndex (0,2,7),true,(8653/50000)⟩, ⟨areaIndex (0,1,7),true,(44773/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[3, 141, 33],⟨areaIndex (0,2,4),true,(210147/500000)⟩⟩, .regular ⟨.polynomial 27,[145, 136, 17],⟨areaIndex (0,3,9),true,(332359/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[143, 34, 14],⟨areaIndex (0,4,7),true,(286611/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 129, 110],⟨areaIndex (1,8,9),true,(162203/500000)⟩⟩,
   .regular ⟨.polynomial 29,[127, 123, 9],⟨areaIndex (2,3,4),true,(315377/1000000)⟩⟩, .regular ⟨.polynomial 47,[38, 41, 18],⟨areaIndex (2,4,5),true,(403987/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 18, 114],⟨areaIndex (4,5,7),true,(317263/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 126, 6, 130, 27],⟨areaIndex (0,2,7),true,(6977/40000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 127, 131, 2, 28],⟨areaIndex (2,5,7),true,(42857/250000)⟩⟩, .regular ⟨.polynomial 31,[48, 28, 153, 9, 113],⟨areaIndex (3,5,8),true,(3547/31250)⟩⟩,
   .regular ⟨.polynomial 48,[164, 10, 49, 85, 110],⟨areaIndex (0,2,5),true,(95853/1000000)⟩⟩, .regular ⟨.polynomial 33,[0, 125, 153, 11, 32],⟨areaIndex (0,3,5),true,(21589/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(21589/200000)⟩, ⟨areaIndex (0,2,5),true,(95853/1000000)⟩, ⟨areaIndex (3,5,8),true,(3547/31250)⟩,
   ⟨areaIndex (2,5,7),true,(42857/250000)⟩, ⟨areaIndex (0,2,7),true,(6977/40000)⟩, ⟨areaIndex (4,5,7),true,(317263/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(403987/1000000)⟩, ⟨areaIndex (2,3,4),true,(315377/1000000)⟩, ⟨areaIndex (1,8,9),true,(162203/500000)⟩,
   ⟨areaIndex (0,4,7),true,(286611/1000000)⟩, ⟨areaIndex (0,3,9),true,(332359/1000000)⟩, ⟨areaIndex (0,2,4),true,(210147/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[143, 120, 20, 2, 19],⟨areaIndex (1,5,8),true,(80401/500000)⟩⟩, .regular ⟨.polynomial 35,[140, 11, 9, 160, 38, 157, 119],⟨areaIndex (4,8,9),true,(25353/200000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 158, 122, 15, 32, 2, 23],⟨areaIndex (2,5,8),true,(77597/500000)⟩⟩, .regular ⟨.polynomial 49,[10, 153, 129, 18, 9, 159, 89],⟨areaIndex (0,4,8),true,(11789/125000)⟩⟩,
   .regular ⟨.polynomial 9,[11, 152, 135, 14, 139, 43, 119],⟨areaIndex (3,4,7),true,(129523/1000000)⟩⟩, .regular ⟨.polynomial 50,[12, 4, 131, 19, 17, 144, 38],⟨areaIndex (1,3,8),true,(95177/500000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 139, 154, 13, 45, 141, 122],⟨areaIndex (4,7,9),true,(94803/1000000)⟩⟩, .regular ⟨.polynomial 11,[153, 12, 150, 138, 94, 2, 93],⟨areaIndex (1,4,7),true,(202329/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[154, 33, 20, 147, 95, 133, 120],⟨areaIndex (2,4,8),true,(12807/100000)⟩⟩, .regular ⟨.polynomial 38,[22, 129, 9, 39, 10, 38, 95],⟨areaIndex (0,7,8),true,(9789/100000)⟩⟩,
   .regular ⟨.polynomial 14,[156, 130, 153, 40, 97, 39, 96],⟨areaIndex (1,7,8),true,(139027/1000000)⟩⟩, .regular ⟨.polynomial 39,[27, 167, 5],⟨areaIndex (0,1,3),true,(220717/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(220717/500000)⟩, ⟨areaIndex (1,7,8),true,(139027/1000000)⟩, ⟨areaIndex (0,7,8),true,(9789/100000)⟩,
   ⟨areaIndex (2,4,8),true,(12807/100000)⟩, ⟨areaIndex (1,4,7),true,(202329/1000000)⟩, ⟨areaIndex (4,7,9),true,(94803/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(95177/500000)⟩, ⟨areaIndex (3,4,7),true,(129523/1000000)⟩, ⟨areaIndex (0,4,8),true,(11789/125000)⟩,
   ⟨areaIndex (2,5,8),true,(77597/500000)⟩, ⟨areaIndex (4,8,9),true,(25353/200000)⟩, ⟨areaIndex (1,5,8),true,(80401/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 52,[28, 8, 151],⟨areaIndex (0,1,4),true,(21587/62500)⟩⟩, .regular ⟨.polynomial 40,[28, 9, 4],⟨areaIndex (0,2,4),true,(84563/200000)⟩⟩,
   .regular ⟨.polynomial 41,[170, 4, 43],⟨areaIndex (0,3,7),true,(79401/250000)⟩⟩, .regular ⟨.polynomial 42,[11, 162, 13],⟨areaIndex (0,4,9),true,(314077/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[155, 15, 41],⟨areaIndex (1,4,5),true,(95121/250000)⟩⟩, .regular ⟨.polynomial 17,[9, 155, 10],⟨areaIndex (1,4,9),true,(97533/250000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 156, 137],⟨areaIndex (1,8,9),true,(325027/1000000)⟩⟩, .regular ⟨.polynomial 19,[154, 150, 14],⟨areaIndex (2,3,4),true,(315523/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 17, 45],⟨areaIndex (2,4,5),true,(204973/500000)⟩⟩, .regular ⟨.polynomial 45,[0],⟨areaIndex (2,4,9),false,(295027/500000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(684477/1000000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(295027/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(295027/500000)⟩, ⟨areaIndex (2,4,5),false,(684477/1000000)⟩, ⟨areaIndex (2,4,9),false,(295027/500000)⟩,
   ⟨areaIndex (2,4,5),true,(204973/500000)⟩, ⟨areaIndex (2,3,4),true,(315523/1000000)⟩, ⟨areaIndex (1,8,9),true,(325027/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(97533/250000)⟩, ⟨areaIndex (1,4,5),true,(95121/250000)⟩, ⟨areaIndex (0,4,9),true,(314077/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(79401/250000)⟩, ⟨areaIndex (0,2,4),true,(84563/200000)⟩, ⟨areaIndex (0,1,4),true,(21587/62500)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[141, 163, 20, 40, 37, 170, 4],⟨areaIndex (2,3,8),true,(341021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[142, 164, 21, 41, 29, 170, 156],⟨areaIndex (2,7,8),true,(103341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[143, 165, 22, 42, 11, 168, 21],⟨areaIndex (3,7,8),true,(12941/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[144, 166, 23, 43, 37, 168, 151],⟨areaIndex (3,8,9),true,(29471/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[144, 3, 184, 43, 143, 137],⟨areaIndex (2,8,9),false,(559529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[145, 4, 185, 44, 29, 41],⟨areaIndex (3,5,8),true,(5733/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[51, 3, 20, 186, 184, 156, 35],⟨areaIndex (4,5,8),true,(3199/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[144, 166, 173, 176, 170, 22, 156],⟨areaIndex (4,7,8),true,(19549/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 27, 163, 167, 200, 20, 19],⟨areaIndex (0,1,7),true,(187697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 28, 164, 168, 46, 19],⟨areaIndex (0,2,7),true,(177799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 29, 165, 169, 150, 193],⟨areaIndex (0,3,7),false,(11831/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 30, 166, 170, 122, 178, 18],⟨areaIndex (1,5,7),true,(175387/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(175387/500000)⟩, ⟨areaIndex (0,3,7),false,(11831/20000)⟩, ⟨areaIndex (0,2,7),true,(177799/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(187697/1000000)⟩, ⟨areaIndex (4,7,8),true,(19549/200000)⟩, ⟨areaIndex (4,5,8),true,(3199/25000)⟩,
   ⟨areaIndex (3,5,8),true,(5733/50000)⟩, ⟨areaIndex (2,8,9),false,(559529/1000000)⟩, ⟨areaIndex (3,8,9),true,(29471/200000)⟩,
   ⟨areaIndex (3,7,8),true,(12941/100000)⟩, ⟨areaIndex (2,7,8),true,(103341/1000000)⟩, ⟨areaIndex (2,3,8),true,(341021/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 31, 167, 171, 122, 162],⟨areaIndex (3,5,7),false,(606433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[15, 30, 165, 168, 51, 176, 18],⟨areaIndex (1,7,8),true,(35077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 157, 166, 12, 18, 163, 162],⟨areaIndex (3,4,7),true,(25997/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 159, 12, 9, 27, 205, 6],⟨areaIndex (0,1,8),true,(82169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 160, 13, 10, 53, 41, 6],⟨areaIndex (0,2,8),true,(204803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 161, 14, 11, 187, 128, 186],⟨areaIndex (1,2,8),true,(32243/200000)⟩⟩,
   .regular ⟨.polynomial 23,[32, 16],⟨areaIndex (0,2,3),true,(708081/1000000)⟩⟩, .regular ⟨.polynomial 24,[17, 163],⟨areaIndex (2,3,5),true,(703191/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 40, 35],⟨areaIndex (0,2,4),true,(85437/200000)⟩⟩, .regular ⟨.polynomial 27,[201, 192, 17],⟨areaIndex (0,3,9),true,(66671/200000)⟩⟩,
   .regular ⟨.polynomial 46,[42, 36, 14],⟨areaIndex (0,4,7),true,(289947/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 185, 166],⟨areaIndex (1,8,9),true,(81577/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(81577/250000)⟩, ⟨areaIndex (0,4,7),true,(289947/1000000)⟩, ⟨areaIndex (0,3,9),true,(66671/200000)⟩,
   ⟨areaIndex (0,2,4),true,(85437/200000)⟩, ⟨areaIndex (2,3,5),true,(703191/1000000)⟩, ⟨areaIndex (0,2,3),true,(708081/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(32243/200000)⟩, ⟨areaIndex (0,2,8),true,(204803/1000000)⟩, ⟨areaIndex (0,1,8),true,(82169/500000)⟩,
   ⟨areaIndex (3,4,7),true,(25997/200000)⟩, ⟨areaIndex (1,7,8),true,(35077/250000)⟩, ⟨areaIndex (3,5,7),false,(606433/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[183, 179, 9],⟨areaIndex (2,3,4),true,(63197/200000)⟩⟩, .regular ⟨.polynomial 47,[40, 46, 18],⟨areaIndex (2,4,5),true,(51403/125000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 18, 170],⟨areaIndex (4,5,7),true,(63741/200000)⟩⟩, .regular ⟨.polynomial 5,[8, 182, 6, 186, 27],⟨areaIndex (0,2,7),true,(44733/250000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 183, 187, 2, 28],⟨areaIndex (2,5,7),true,(35129/200000)⟩⟩, .regular ⟨.polynomial 31,[53, 28, 209, 9, 169],⟨areaIndex (3,5,8),true,(2869/25000)⟩⟩,
   .regular ⟨.polynomial 48,[220, 10, 54, 141, 166],⟨areaIndex (0,2,5),true,(6039/62500)⟩⟩, .regular ⟨.polynomial 33,[0, 181, 209, 11, 32],⟨areaIndex (0,3,5),true,(10867/100000)⟩⟩,
   .regular ⟨.polynomial 34,[199, 176, 20, 2, 19],⟨areaIndex (1,5,8),true,(163439/1000000)⟩⟩, .regular ⟨.polynomial 35,[196, 11, 9, 216, 39, 213, 175],⟨areaIndex (4,8,9),true,(127631/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 214, 178, 15, 32, 2, 23],⟨areaIndex (2,5,8),true,(78959/500000)⟩⟩, .regular ⟨.polynomial 49,[10, 209, 185, 18, 9, 215, 145],⟨areaIndex (0,4,8),true,(23891/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(23891/250000)⟩, ⟨areaIndex (2,5,8),true,(78959/500000)⟩, ⟨areaIndex (4,8,9),true,(127631/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(163439/1000000)⟩, ⟨areaIndex (0,3,5),true,(10867/100000)⟩, ⟨areaIndex (0,2,5),true,(6039/62500)⟩,
   ⟨areaIndex (3,5,8),true,(2869/25000)⟩, ⟨areaIndex (2,5,7),true,(35129/200000)⟩, ⟨areaIndex (0,2,7),true,(44733/250000)⟩,
   ⟨areaIndex (4,5,7),true,(63741/200000)⟩, ⟨areaIndex (2,4,5),true,(51403/125000)⟩, ⟨areaIndex (2,3,4),true,(63197/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 9,[11, 208, 191, 14, 195, 44, 175],⟨areaIndex (3,4,7),true,(2617/20000)⟩⟩, .regular ⟨.polynomial 50,[12, 4, 187, 19, 17, 200, 38],⟨areaIndex (1,3,8),true,(192897/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 195, 210, 13, 46, 197, 178],⟨areaIndex (4,7,9),true,(24017/250000)⟩⟩, .regular ⟨.polynomial 11,[209, 12, 206, 194, 150, 2, 149],⟨areaIndex (1,4,7),true,(203181/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[210, 33, 20, 203, 151, 189, 176],⟨areaIndex (2,4,8),true,(128521/1000000)⟩⟩, .regular ⟨.polynomial 38,[22, 185, 9, 39, 10, 38, 151],⟨areaIndex (0,7,8),true,(98771/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[212, 186, 209, 40, 153, 39, 152],⟨areaIndex (1,7,8),true,(70263/500000)⟩⟩, .regular ⟨.polynomial 39,[27, 223, 5],⟨areaIndex (0,1,3),true,(90047/200000)⟩⟩,
   .regular ⟨.polynomial 52,[28, 8, 207],⟨areaIndex (0,1,4),true,(176451/500000)⟩⟩, .regular ⟨.polynomial 40,[28, 9, 4],⟨areaIndex (0,2,4),true,(53611/125000)⟩⟩,
   .regular ⟨.polynomial 41,[226, 4, 43],⟨areaIndex (0,3,7),true,(321181/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 218, 13],⟨areaIndex (0,4,9),true,(63239/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(63239/200000)⟩, ⟨areaIndex (0,3,7),true,(321181/1000000)⟩, ⟨areaIndex (0,2,4),true,(53611/125000)⟩,
   ⟨areaIndex (0,1,4),true,(176451/500000)⟩, ⟨areaIndex (0,1,3),true,(90047/200000)⟩, ⟨areaIndex (1,7,8),true,(70263/500000)⟩,
   ⟨areaIndex (0,7,8),true,(98771/1000000)⟩, ⟨areaIndex (2,4,8),true,(128521/1000000)⟩, ⟨areaIndex (1,4,7),true,(203181/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(24017/250000)⟩, ⟨areaIndex (1,3,8),true,(192897/1000000)⟩, ⟨areaIndex (3,4,7),true,(2617/20000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 43,[211, 15, 41],⟨areaIndex (1,4,5),true,(384399/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 211, 10],⟨areaIndex (1,4,9),true,(392249/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 212, 193],⟨areaIndex (1,8,9),true,(163263/500000)⟩⟩, .regular ⟨.polynomial 19,[210, 206, 14],⟨areaIndex (2,3,4),true,(6337/20000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 17, 45],⟨areaIndex (2,4,5),true,(414399/1000000)⟩⟩, .regular ⟨.polynomial 45,[0],⟨areaIndex (2,4,9),false,(585601/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(13663/20000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(585601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[197, 219, 20, 40, 37, 226, 4],⟨areaIndex (2,3,8),true,(341989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[198, 220, 21, 41, 29, 226, 212],⟨areaIndex (2,7,8),true,(103913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[199, 221, 22, 42, 11, 224, 21],⟨areaIndex (3,7,8),true,(65237/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[200, 222, 23, 43, 37, 224, 207],⟨areaIndex (3,8,9),true,(147799/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(147799/1000000)⟩, ⟨areaIndex (3,7,8),true,(65237/500000)⟩, ⟨areaIndex (2,7,8),true,(103913/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(341989/1000000)⟩, ⟨areaIndex (2,3,4),false,(585601/1000000)⟩, ⟨areaIndex (2,4,5),false,(13663/20000)⟩,
   ⟨areaIndex (2,4,9),false,(585601/1000000)⟩, ⟨areaIndex (2,4,5),true,(414399/1000000)⟩, ⟨areaIndex (2,3,4),true,(6337/20000)⟩,
   ⟨areaIndex (1,8,9),true,(163263/500000)⟩, ⟨areaIndex (1,4,9),true,(392249/1000000)⟩, ⟨areaIndex (1,4,5),true,(384399/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[200, 3, 240, 43, 28, 40],⟨areaIndex (3,5,8),true,(23031/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[50, 2, 19, 241, 239, 211, 34],⟨areaIndex (4,5,8),true,(32121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[199, 221, 228, 231, 225, 21, 211],⟨areaIndex (4,7,8),true,(48903/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 26, 218, 222, 255, 19, 18],⟨areaIndex (0,1,7),true,(5969/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 27, 219, 223, 45, 18],⟨areaIndex (0,2,7),true,(180563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[9, 28, 220, 224, 205, 248],⟨areaIndex (0,3,7),false,(23571/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 29, 221, 225, 177, 233, 17],⟨areaIndex (1,5,7),true,(175971/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 30, 222, 226, 177, 217],⟨areaIndex (3,5,7),false,(151037/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[14, 29, 220, 223, 50, 231, 17],⟨areaIndex (1,7,8),true,(141277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 213, 10, 8, 25, 259, 5],⟨areaIndex (0,1,8),true,(10417/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 214, 11, 9, 51, 39, 5],⟨areaIndex (0,2,8),true,(51687/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 215, 12, 10, 241, 182, 240],⟨areaIndex (1,2,8),true,(161801/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(161801/1000000)⟩, ⟨areaIndex (0,2,8),true,(51687/250000)⟩, ⟨areaIndex (0,1,8),true,(10417/62500)⟩,
   ⟨areaIndex (1,7,8),true,(141277/1000000)⟩, ⟨areaIndex (3,5,7),false,(151037/250000)⟩, ⟨areaIndex (1,5,7),true,(175971/500000)⟩,
   ⟨areaIndex (0,3,7),false,(23571/40000)⟩, ⟨areaIndex (0,2,7),true,(180563/1000000)⟩, ⟨areaIndex (0,1,7),true,(5969/31250)⟩,
   ⟨areaIndex (4,7,8),true,(48903/500000)⟩, ⟨areaIndex (4,5,8),true,(32121/250000)⟩, ⟨areaIndex (3,5,8),true,(23031/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 23,[30, 14],⟨areaIndex (0,2,3),true,(354767/500000)⟩⟩, .regular ⟨.polynomial 24,[15, 217],⟨areaIndex (2,3,5),true,(703763/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 38, 33],⟨areaIndex (0,2,4),true,(430833/1000000)⟩⟩, .regular ⟨.polynomial 27,[255, 246, 15],⟨areaIndex (0,3,9),true,(333799/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[40, 34, 13],⟨areaIndex (0,4,7),true,(292141/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 239, 220],⟨areaIndex (1,8,9),true,(327277/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[37, 43, 16],⟨areaIndex (2,4,5),true,(414923/1000000)⟩⟩, .regular ⟨.polynomial 30,[17, 16, 223],⟨areaIndex (4,5,7),true,(31929/100000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 235, 5, 239, 24],⟨areaIndex (0,2,7),true,(181103/1000000)⟩⟩, .regular ⟨.polynomial 6,[7, 236, 240, 2, 25],⟨areaIndex (2,5,7),true,(177659/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[50, 25, 262, 8, 222],⟨areaIndex (3,5,8),true,(23043/200000)⟩⟩, .regular ⟨.polynomial 48,[273, 9, 51, 194, 219],⟨areaIndex (0,2,5),true,(48441/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(48441/500000)⟩, ⟨areaIndex (3,5,8),true,(23043/200000)⟩, ⟨areaIndex (2,5,7),true,(177659/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(181103/1000000)⟩, ⟨areaIndex (4,5,7),true,(31929/100000)⟩, ⟨areaIndex (2,4,5),true,(414923/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(327277/1000000)⟩, ⟨areaIndex (0,4,7),true,(292141/1000000)⟩, ⟨areaIndex (0,3,9),true,(333799/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(430833/1000000)⟩, ⟨areaIndex (2,3,5),true,(703763/1000000)⟩, ⟨areaIndex (0,2,3),true,(354767/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 33,[0, 234, 262, 10, 29],⟨areaIndex (0,3,5),true,(21799/200000)⟩⟩, .regular ⟨.polynomial 34,[252, 229, 18, 2, 17],⟨areaIndex (1,5,8),true,(2571/15625)⟩⟩,
   .regular ⟨.polynomial 35,[249, 10, 8, 269, 36, 266, 228],⟨areaIndex (4,8,9),true,(16007/125000)⟩⟩, .regular ⟨.polynomial 8,[5, 267, 231, 14, 29, 2, 21],⟨areaIndex (2,5,8),true,(159237/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[36, 262, 238, 17, 9, 268, 198],⟨areaIndex (0,4,8),true,(12029/125000)⟩⟩, .regular ⟨.polynomial 9,[37, 261, 244, 13, 248, 41, 228],⟨areaIndex (3,4,7),true,(32829/250000)⟩⟩,
   .regular ⟨.polynomial 50,[38, 4, 240, 18, 16, 253, 35],⟨areaIndex (1,3,8),true,(194149/1000000)⟩⟩, .regular ⟨.polynomial 51,[14, 248, 263, 39, 43, 250, 231],⟨areaIndex (4,7,9),true,(3019/31250)⟩⟩,
   .regular ⟨.polynomial 11,[262, 12, 259, 247, 203, 2, 202],⟨areaIndex (1,4,7),true,(40701/200000)⟩⟩, .regular ⟨.polynomial 37,[263, 31, 19, 256, 204, 242, 229],⟨areaIndex (2,4,8),true,(128723/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[21, 238, 9, 36, 10, 35, 204],⟨areaIndex (0,7,8),true,(12397/125000)⟩⟩, .regular ⟨.polynomial 39,[25, 275, 4],⟨areaIndex (0,1,3),true,(453821/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(453821/1000000)⟩, ⟨areaIndex (0,7,8),true,(12397/125000)⟩, ⟨areaIndex (2,4,8),true,(128723/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(40701/200000)⟩, ⟨areaIndex (4,7,9),true,(3019/31250)⟩, ⟨areaIndex (1,3,8),true,(194149/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(32829/250000)⟩, ⟨areaIndex (0,4,8),true,(12029/125000)⟩, ⟨areaIndex (2,5,8),true,(159237/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(16007/125000)⟩, ⟨areaIndex (1,5,8),true,(2571/15625)⟩, ⟨areaIndex (0,3,5),true,(21799/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 52,[26, 7, 259],⟨areaIndex (0,1,4),true,(5561/15625)⟩⟩, .regular ⟨.polynomial 40,[26, 8, 3],⟨areaIndex (0,2,4),true,(431703/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[278, 3, 39],⟨areaIndex (0,3,7),true,(6453/20000)⟩⟩, .regular ⟨.polynomial 42,[10, 270, 12],⟨areaIndex (0,4,9),true,(39661/125000)⟩⟩,
   .regular ⟨.polynomial 43,[263, 14, 38],⟨areaIndex (1,4,5),true,(96507/250000)⟩⟩, .regular ⟨.polynomial 17,[8, 263, 9],⟨areaIndex (1,4,9),true,(393113/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[261, 257, 12],⟨areaIndex (2,3,4),true,(79329/250000)⟩⟩, .regular ⟨.polynomial 44,[9, 15, 41],⟨areaIndex (2,4,5),true,(104111/250000)⟩⟩,
   .regular ⟨.polynomial 45,[0],⟨areaIndex (2,4,9),false,(145889/250000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(170671/250000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(145889/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[248, 270, 18, 37, 34, 277, 4],⟨areaIndex (2,3,8),true,(214/625)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(214/625)⟩, ⟨areaIndex (2,3,4),false,(145889/250000)⟩, ⟨areaIndex (2,4,5),false,(170671/250000)⟩,
   ⟨areaIndex (2,4,9),false,(145889/250000)⟩, ⟨areaIndex (2,4,5),true,(104111/250000)⟩, ⟨areaIndex (2,3,4),true,(79329/250000)⟩,
   ⟨areaIndex (1,4,9),true,(393113/1000000)⟩, ⟨areaIndex (1,4,5),true,(96507/250000)⟩, ⟨areaIndex (0,4,9),true,(39661/125000)⟩,
   ⟨areaIndex (0,3,7),true,(6453/20000)⟩, ⟨areaIndex (0,2,4),true,(431703/1000000)⟩, ⟨areaIndex (0,1,4),true,(5561/15625)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[249, 271, 19, 38, 27, 277, 263],⟨areaIndex (2,7,8),true,(104189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[250, 272, 20, 39, 10, 275, 19],⟨areaIndex (3,7,8),true,(130887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[251, 273, 21, 40, 34, 275, 258],⟨areaIndex (3,8,9),true,(74013/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[251, 3, 291, 40, 26, 37],⟨areaIndex (3,5,8),true,(11539/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[46, 2, 17, 292, 290, 262, 32],⟨areaIndex (4,5,8),true,(128713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[250, 272, 279, 282, 276, 19, 262],⟨areaIndex (4,7,8),true,(97833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 24, 269, 273, 306, 18, 17],⟨areaIndex (0,1,7),true,(192401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 25, 270, 274, 42, 17],⟨areaIndex (0,2,7),true,(45469/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[9, 26, 271, 275, 256, 299],⟨areaIndex (0,3,7),false,(588219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 27, 272, 276, 228, 284, 16],⟨areaIndex (1,5,7),true,(352457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 28, 273, 277, 228, 268],⟨areaIndex (3,5,7),false,(301543/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[14, 27, 271, 274, 47, 282, 41],⟨areaIndex (1,7,8),true,(70863/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(70863/500000)⟩, ⟨areaIndex (3,5,7),false,(301543/500000)⟩, ⟨areaIndex (1,5,7),true,(352457/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(588219/1000000)⟩, ⟨areaIndex (0,2,7),true,(45469/250000)⟩, ⟨areaIndex (0,1,7),true,(192401/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(97833/1000000)⟩, ⟨areaIndex (4,5,8),true,(128713/1000000)⟩, ⟨areaIndex (3,5,8),true,(11539/100000)⟩,
   ⟨areaIndex (3,8,9),true,(74013/500000)⟩, ⟨areaIndex (3,7,8),true,(130887/1000000)⟩, ⟨areaIndex (2,7,8),true,(104189/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 264, 10, 8, 24, 310, 5],⟨areaIndex (0,1,8),true,(167659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 265, 11, 9, 48, 37, 5],⟨areaIndex (0,2,8),true,(207619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 266, 12, 10, 292, 233, 291],⟨areaIndex (1,2,8),true,(162049/1000000)⟩⟩, .regular ⟨.polynomial 23,[28, 14],⟨areaIndex (0,2,3),true,(142043/200000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 268],⟨areaIndex (2,3,5),true,(704039/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 36, 31],⟨areaIndex (0,2,4),true,(216287/500000)⟩⟩,
   .regular ⟨.polynomial 27,[306, 297, 15],⟨areaIndex (0,3,9),true,(167013/500000)⟩⟩, .regular ⟨.polynomial 46,[38, 32, 13],⟨areaIndex (0,4,7),true,(293241/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 290, 271],⟨areaIndex (1,8,9),true,(163863/500000)⟩⟩, .regular ⟨.polynomial 47,[35, 41, 16],⟨areaIndex (2,4,5),true,(416673/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 16, 274],⟨areaIndex (4,5,7),true,(159773/500000)⟩⟩, .regular ⟨.polynomial 5,[7, 286, 5, 290, 24],⟨areaIndex (0,2,7),true,(182123/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(182123/1000000)⟩, ⟨areaIndex (4,5,7),true,(159773/500000)⟩, ⟨areaIndex (2,4,5),true,(416673/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(163863/500000)⟩, ⟨areaIndex (0,4,7),true,(293241/1000000)⟩, ⟨areaIndex (0,3,9),true,(167013/500000)⟩,
   ⟨areaIndex (0,2,4),true,(216287/500000)⟩, ⟨areaIndex (2,3,5),true,(704039/1000000)⟩, ⟨areaIndex (0,2,3),true,(142043/200000)⟩,
   ⟨areaIndex (1,2,8),true,(162049/1000000)⟩, ⟨areaIndex (0,2,8),true,(207619/1000000)⟩, ⟨areaIndex (0,1,8),true,(167659/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 6,[7, 287, 291, 2, 25],⟨areaIndex (2,5,7),true,(35721/200000)⟩⟩, .regular ⟨.polynomial 31,[48, 25, 313, 8, 273],⟨areaIndex (3,5,8),true,(115419/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[324, 9, 49, 245, 270],⟨areaIndex (0,2,5),true,(97/1000)⟩⟩, .regular ⟨.polynomial 33,[0, 285, 313, 10, 29],⟨areaIndex (0,3,5),true,(109123/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[303, 280, 18, 2, 17],⟨areaIndex (1,5,8),true,(165051/1000000)⟩⟩, .regular ⟨.polynomial 35,[300, 10, 8, 320, 35, 317, 279],⟨areaIndex (4,8,9),true,(128243/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 318, 282, 14, 29, 2, 21],⟨areaIndex (2,5,8),true,(79927/500000)⟩⟩, .regular ⟨.polynomial 49,[36, 313, 289, 17, 9, 319, 249],⟨areaIndex (0,4,8),true,(24137/250000)⟩⟩,
   .regular ⟨.polynomial 9,[37, 312, 295, 13, 299, 40, 279],⟨areaIndex (3,4,7),true,(65779/500000)⟩⟩, .regular ⟨.polynomial 50,[38, 4, 291, 18, 16, 304, 35],⟨areaIndex (1,3,8),true,(194701/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 299, 314, 39, 42, 301, 282],⟨areaIndex (4,7,9),true,(48443/500000)⟩⟩, .regular ⟨.polynomial 11,[313, 12, 310, 298, 254, 2, 253],⟨areaIndex (1,4,7),true,(101829/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(101829/500000)⟩, ⟨areaIndex (4,7,9),true,(48443/500000)⟩, ⟨areaIndex (1,3,8),true,(194701/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(65779/500000)⟩, ⟨areaIndex (0,4,8),true,(24137/250000)⟩, ⟨areaIndex (2,5,8),true,(79927/500000)⟩,
   ⟨areaIndex (4,8,9),true,(128243/1000000)⟩, ⟨areaIndex (1,5,8),true,(165051/1000000)⟩, ⟨areaIndex (0,3,5),true,(109123/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(97/1000)⟩, ⟨areaIndex (3,5,8),true,(115419/1000000)⟩, ⟨areaIndex (2,5,7),true,(35721/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 37,[314, 31, 19, 307, 255, 293, 280],⟨areaIndex (2,4,8),true,(64407/500000)⟩⟩, .regular ⟨.polynomial 38,[21, 289, 9, 36, 10, 35, 255],⟨areaIndex (0,7,8),true,(19871/200000)⟩⟩,
   .regular ⟨.polynomial 39,[25, 326, 4],⟨areaIndex (0,1,3),true,(1423/3125)⟩⟩, .regular ⟨.polynomial 52,[26, 7, 310],⟨areaIndex (0,1,4),true,(357207/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[26, 8, 3],⟨areaIndex (0,2,4),true,(432981/1000000)⟩⟩, .regular ⟨.polynomial 41,[329, 3, 39],⟨areaIndex (0,3,7),true,(161621/500000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 321, 12],⟨areaIndex (0,4,9),true,(317791/1000000)⟩⟩, .regular ⟨.polynomial 43,[314, 14, 38],⟨areaIndex (1,4,5),true,(96691/250000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 314, 9],⟨areaIndex (1,4,9),true,(49193/125000)⟩⟩, .regular ⟨.polynomial 19,[312, 308, 12],⟨areaIndex (2,3,4),true,(158779/500000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 15, 41],⟨areaIndex (2,4,5),true,(417381/1000000)⟩⟩, .regular ⟨.polynomial 45,[0],⟨areaIndex (2,4,9),false,(582619/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(582619/1000000)⟩, ⟨areaIndex (2,4,5),true,(417381/1000000)⟩, ⟨areaIndex (2,3,4),true,(158779/500000)⟩,
   ⟨areaIndex (1,4,9),true,(49193/125000)⟩, ⟨areaIndex (1,4,5),true,(96691/250000)⟩, ⟨areaIndex (0,4,9),true,(317791/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(161621/500000)⟩, ⟨areaIndex (0,2,4),true,(432981/1000000)⟩, ⟨areaIndex (0,1,4),true,(357207/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(1423/3125)⟩, ⟨areaIndex (0,7,8),true,(19871/200000)⟩, ⟨areaIndex (2,4,8),true,(64407/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(341221/500000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(582619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[299, 321, 18, 37, 34, 328, 4],⟨areaIndex (2,3,8),true,(171297/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[300, 322, 19, 38, 27, 328, 314],⟨areaIndex (2,7,8),true,(52159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[301, 323, 20, 39, 10, 326, 19],⟨areaIndex (3,7,8),true,(131069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[302, 324, 21, 40, 34, 326, 309],⟨areaIndex (3,8,9),true,(29627/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[302, 3, 342, 40, 26, 37],⟨areaIndex (3,5,8),true,(28873/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[46, 2, 17, 343, 341, 313, 32],⟨areaIndex (4,5,8),true,(128817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[301, 323, 330, 333, 327, 19, 313],⟨areaIndex (4,7,8),true,(19569/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 24, 320, 324, 357, 18, 17],⟨areaIndex (0,1,7),true,(38603/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 25, 321, 325, 42, 17],⟨areaIndex (0,2,7),true,(182481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[9, 26, 322, 326, 307, 350],⟨areaIndex (0,3,7),false,(587733/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(587733/1000000)⟩, ⟨areaIndex (0,2,7),true,(182481/1000000)⟩, ⟨areaIndex (0,1,7),true,(38603/200000)⟩,
   ⟨areaIndex (4,7,8),true,(19569/200000)⟩, ⟨areaIndex (4,5,8),true,(128817/1000000)⟩, ⟨areaIndex (3,5,8),true,(28873/250000)⟩,
   ⟨areaIndex (3,8,9),true,(29627/200000)⟩, ⟨areaIndex (3,7,8),true,(131069/1000000)⟩, ⟨areaIndex (2,7,8),true,(52159/500000)⟩,
   ⟨areaIndex (2,3,8),true,(171297/500000)⟩, ⟨areaIndex (2,3,4),false,(582619/1000000)⟩, ⟨areaIndex (2,4,5),false,(341221/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 27, 323, 327, 279, 335, 16],⟨areaIndex (1,5,7),true,(352693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 28, 324, 328, 279, 319],⟨areaIndex (3,5,7),false,(602597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[14, 27, 322, 325, 47, 333, 41],⟨areaIndex (1,7,8),true,(2839/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 315, 10, 8, 24, 361, 5],⟨areaIndex (0,1,8),true,(42023/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 316, 11, 9, 48, 37, 5],⟨areaIndex (0,2,8),true,(208021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 317, 12, 10, 343, 284, 342],⟨areaIndex (1,2,8),true,(81081/500000)⟩⟩,
   .regular ⟨.polynomial 23,[28, 14],⟨areaIndex (0,2,3),true,(710523/1000000)⟩⟩, .regular ⟨.polynomial 24,[15, 319],⟨areaIndex (2,3,5),true,(88021/125000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 36, 31],⟨areaIndex (0,2,4),true,(433383/1000000)⟩⟩, .regular ⟨.polynomial 27,[357, 348, 15],⟨areaIndex (0,3,9),true,(66827/200000)⟩⟩,
   .regular ⟨.polynomial 46,[38, 32, 13],⟨areaIndex (0,4,7),true,(73437/250000)⟩⟩, .regular ⟨.polynomial 28,[8, 341, 322],⟨areaIndex (1,8,9),true,(6559/20000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(6559/20000)⟩, ⟨areaIndex (0,4,7),true,(73437/250000)⟩, ⟨areaIndex (0,3,9),true,(66827/200000)⟩,
   ⟨areaIndex (0,2,4),true,(433383/1000000)⟩, ⟨areaIndex (2,3,5),true,(88021/125000)⟩, ⟨areaIndex (0,2,3),true,(710523/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(81081/500000)⟩, ⟨areaIndex (0,2,8),true,(208021/1000000)⟩, ⟨areaIndex (0,1,8),true,(42023/250000)⟩,
   ⟨areaIndex (1,7,8),true,(2839/20000)⟩, ⟨areaIndex (3,5,7),false,(602597/1000000)⟩, ⟨areaIndex (1,5,7),true,(352693/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 47,[35, 41, 16],⟨areaIndex (2,4,5),true,(83497/200000)⟩⟩, .regular ⟨.polynomial 30,[17, 16, 325],⟨areaIndex (4,5,7),true,(159831/500000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 337, 5, 341, 24],⟨areaIndex (0,2,7),true,(91297/500000)⟩⟩, .regular ⟨.polynomial 6,[7, 338, 342, 2, 25],⟨areaIndex (2,5,7),true,(89521/500000)⟩⟩,
   .regular ⟨.polynomial 31,[48, 25, 364, 8, 324],⟨areaIndex (3,5,8),true,(57753/500000)⟩⟩, .regular ⟨.polynomial 48,[375, 9, 49, 296, 321],⟨areaIndex (0,2,5),true,(12131/125000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 336, 364, 10, 29],⟨areaIndex (0,3,5),true,(21837/200000)⟩⟩, .regular ⟨.polynomial 34,[354, 331, 18, 2, 17],⟨areaIndex (1,5,8),true,(165281/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[351, 10, 8, 371, 35, 368, 330],⟨areaIndex (4,8,9),true,(25667/200000)⟩⟩, .regular ⟨.polynomial 8,[5, 369, 333, 14, 29, 2, 21],⟨areaIndex (2,5,8),true,(160139/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[36, 364, 340, 17, 9, 370, 300],⟨areaIndex (0,4,8),true,(96697/1000000)⟩⟩, .regular ⟨.polynomial 9,[37, 363, 346, 13, 350, 40, 330],⟨areaIndex (3,4,7),true,(65837/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(65837/500000)⟩, ⟨areaIndex (0,4,8),true,(96697/1000000)⟩, ⟨areaIndex (2,5,8),true,(160139/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(25667/200000)⟩, ⟨areaIndex (1,5,8),true,(165281/1000000)⟩, ⟨areaIndex (0,3,5),true,(21837/200000)⟩,
   ⟨areaIndex (0,2,5),true,(12131/125000)⟩, ⟨areaIndex (3,5,8),true,(57753/500000)⟩, ⟨areaIndex (2,5,7),true,(89521/500000)⟩,
   ⟨areaIndex (0,2,7),true,(91297/500000)⟩, ⟨areaIndex (4,5,7),true,(159831/500000)⟩, ⟨areaIndex (2,4,5),true,(83497/200000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 50,[38, 4, 342, 18, 16, 355, 35],⟨areaIndex (1,3,8),true,(24371/125000)⟩⟩, .regular ⟨.polynomial 51,[14, 350, 365, 39, 42, 352, 333],⟨areaIndex (4,7,9),true,(97017/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[364, 12, 361, 349, 305, 2, 304],⟨areaIndex (1,4,7),true,(203729/1000000)⟩⟩, .regular ⟨.polynomial 37,[365, 31, 19, 358, 306, 344, 331],⟨areaIndex (2,4,8),true,(25771/200000)⟩⟩,
   .regular ⟨.polynomial 38,[21, 340, 9, 36, 10, 35, 306],⟨areaIndex (0,7,8),true,(24859/250000)⟩⟩, .regular ⟨.polynomial 39,[25, 377, 4],⟨areaIndex (0,1,3),true,(22803/50000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 7, 361],⟨areaIndex (0,1,4),true,(357789/1000000)⟩⟩, .regular ⟨.polynomial 40,[26, 8, 3],⟨areaIndex (0,2,4),true,(433573/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[380, 3, 39],⟨areaIndex (0,3,7),true,(64701/200000)⟩⟩, .regular ⟨.polynomial 42,[10, 372, 12],⟨areaIndex (0,4,9),true,(19877/62500)⟩⟩,
   .regular ⟨.polynomial 43,[365, 14, 38],⟨areaIndex (1,4,5),true,(193549/500000)⟩⟩, .regular ⟨.polynomial 17,[8, 365, 9],⟨areaIndex (1,4,9),true,(196873/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(196873/500000)⟩, ⟨areaIndex (1,4,5),true,(193549/500000)⟩, ⟨areaIndex (0,4,9),true,(19877/62500)⟩,
   ⟨areaIndex (0,3,7),true,(64701/200000)⟩, ⟨areaIndex (0,2,4),true,(433573/1000000)⟩, ⟨areaIndex (0,1,4),true,(357789/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(22803/50000)⟩, ⟨areaIndex (0,7,8),true,(24859/250000)⟩, ⟨areaIndex (2,4,8),true,(25771/200000)⟩,
   ⟨areaIndex (1,4,7),true,(203729/1000000)⟩, ⟨areaIndex (4,7,9),true,(97017/1000000)⟩, ⟨areaIndex (1,3,8),true,(24371/125000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 19,[363, 359, 12],⟨areaIndex (2,3,4),true,(158837/500000)⟩⟩, .regular ⟨.polynomial 44,[9, 15, 41],⟨areaIndex (2,4,5),true,(417811/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0],⟨areaIndex (2,4,9),false,(582189/1000000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(341163/500000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(582189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[350, 372, 18, 37, 34, 379, 4],⟨areaIndex (2,3,8),true,(171341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[351, 373, 19, 38, 27, 379, 365],⟨areaIndex (2,7,8),true,(52189/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[352, 374, 20, 39, 10, 377, 19],⟨areaIndex (3,7,8),true,(8197/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[353, 375, 21, 40, 34, 377, 360],⟨areaIndex (3,8,9),true,(74093/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[353, 3, 393, 40, 26, 37],⟨areaIndex (3,5,8),true,(5777/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[46, 2, 17, 394, 392, 364, 32],⟨areaIndex (4,5,8),true,(25773/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[352, 374, 381, 384, 378, 19, 364],⟨areaIndex (4,7,8),true,(97851/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(97851/1000000)⟩, ⟨areaIndex (4,5,8),true,(25773/200000)⟩, ⟨areaIndex (3,5,8),true,(5777/50000)⟩,
   ⟨areaIndex (3,8,9),true,(74093/500000)⟩, ⟨areaIndex (3,7,8),true,(8197/62500)⟩, ⟨areaIndex (2,7,8),true,(52189/500000)⟩,
   ⟨areaIndex (2,3,8),true,(171341/500000)⟩, ⟨areaIndex (2,3,4),false,(582189/1000000)⟩, ⟨areaIndex (2,4,5),false,(341163/500000)⟩,
   ⟨areaIndex (2,4,9),false,(582189/1000000)⟩, ⟨areaIndex (2,4,5),true,(417811/1000000)⟩, ⟨areaIndex (2,3,4),true,(158837/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 24, 371, 375, 408, 18, 17],⟨areaIndex (0,1,7),true,(193293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 25, 372, 376, 42, 17],⟨areaIndex (0,2,7),true,(4569/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[9, 26, 373, 377, 358, 401],⟨areaIndex (0,3,7),false,(587509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 27, 374, 378, 330, 386, 16],⟨areaIndex (1,5,7),true,(441/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 28, 375, 379, 330, 370],⟨areaIndex (3,5,7),false,(602373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[14, 27, 373, 376, 47, 384, 41],⟨areaIndex (1,7,8),true,(17757/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 366, 10, 8, 24, 412, 5],⟨areaIndex (0,1,8),true,(168289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 367, 11, 9, 48, 37, 5],⟨areaIndex (0,2,8),true,(104101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 368, 12, 10, 394, 335, 393],⟨areaIndex (1,2,8),true,(162213/1000000)⟩⟩, .regular ⟨.polynomial 23,[28, 14],⟨areaIndex (0,2,3),true,(88833/125000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 370],⟨areaIndex (2,3,5),true,(176057/250000)⟩⟩, .regular ⟨.polynomial 26,[3, 36, 31],⟨areaIndex (0,2,4),true,(216877/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(216877/500000)⟩, ⟨areaIndex (2,3,5),true,(176057/250000)⟩, ⟨areaIndex (0,2,3),true,(88833/125000)⟩,
   ⟨areaIndex (1,2,8),true,(162213/1000000)⟩, ⟨areaIndex (0,2,8),true,(104101/500000)⟩, ⟨areaIndex (0,1,8),true,(168289/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(17757/125000)⟩, ⟨areaIndex (3,5,7),false,(602373/1000000)⟩, ⟨areaIndex (1,5,7),true,(441/1250)⟩,
   ⟨areaIndex (0,3,7),false,(587509/1000000)⟩, ⟨areaIndex (0,2,7),true,(4569/25000)⟩, ⟨areaIndex (0,1,7),true,(193293/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 27,[408, 399, 15],⟨areaIndex (0,3,9),true,(167093/500000)⟩⟩, .regular ⟨.polynomial 46,[38, 32, 13],⟨areaIndex (0,4,7),true,(9187/31250)⟩⟩,
   .regular ⟨.polynomial 28,[8, 392, 373],⟨areaIndex (1,8,9),true,(41007/125000)⟩⟩, .regular ⟨.polynomial 47,[35, 41, 16],⟨areaIndex (2,4,5),true,(417859/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 16, 376],⟨areaIndex (4,5,7),true,(79929/250000)⟩⟩, .regular ⟨.polynomial 5,[7, 388, 5, 392, 24],⟨areaIndex (0,2,7),true,(182811/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 389, 393, 2, 25],⟨areaIndex (2,5,7),true,(44811/250000)⟩⟩, .regular ⟨.polynomial 31,[48, 25, 415, 8, 375],⟨areaIndex (3,5,8),true,(57773/500000)⟩⟩,
   .regular ⟨.polynomial 48,[426, 9, 49, 347, 372],⟨areaIndex (0,2,5),true,(97071/1000000)⟩⟩, .regular ⟨.polynomial 33,[0, 387, 415, 10, 29],⟨areaIndex (0,3,5),true,(21843/200000)⟩⟩,
   .regular ⟨.polynomial 34,[405, 382, 18, 2, 17],⟨areaIndex (1,5,8),true,(82693/500000)⟩⟩, .regular ⟨.polynomial 35,[402, 10, 8, 422, 35, 419, 381],⟨areaIndex (4,8,9),true,(128379/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(128379/1000000)⟩, ⟨areaIndex (1,5,8),true,(82693/500000)⟩, ⟨areaIndex (0,3,5),true,(21843/200000)⟩,
   ⟨areaIndex (0,2,5),true,(97071/1000000)⟩, ⟨areaIndex (3,5,8),true,(57773/500000)⟩, ⟨areaIndex (2,5,7),true,(44811/250000)⟩,
   ⟨areaIndex (0,2,7),true,(182811/1000000)⟩, ⟨areaIndex (4,5,7),true,(79929/250000)⟩, ⟨areaIndex (2,4,5),true,(417859/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(41007/125000)⟩, ⟨areaIndex (0,4,7),true,(9187/31250)⟩, ⟨areaIndex (0,3,9),true,(167093/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 8,[5, 420, 384, 14, 29, 2, 21],⟨areaIndex (2,5,8),true,(160271/1000000)⟩⟩, .regular ⟨.polynomial 49,[36, 415, 391, 17, 9, 421, 351],⟨areaIndex (0,4,8),true,(48383/500000)⟩⟩,
   .regular ⟨.polynomial 9,[37, 414, 397, 13, 401, 40, 381],⟨areaIndex (3,4,7),true,(13173/100000)⟩⟩, .regular ⟨.polynomial 50,[38, 4, 393, 18, 16, 406, 35],⟨areaIndex (1,3,8),true,(97547/500000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 401, 416, 39, 42, 403, 384],⟨areaIndex (4,7,9),true,(97079/1000000)⟩⟩, .regular ⟨.polynomial 11,[415, 12, 412, 400, 356, 2, 355],⟨areaIndex (1,4,7),true,(203763/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[416, 31, 19, 409, 357, 395, 382],⟨areaIndex (2,4,8),true,(64437/500000)⟩⟩, .regular ⟨.polynomial 38,[21, 391, 9, 36, 10, 35, 357],⟨areaIndex (0,7,8),true,(99473/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[25, 428, 4],⟨areaIndex (0,1,3),true,(456383/1000000)⟩⟩, .regular ⟨.polynomial 52,[26, 7, 412],⟨areaIndex (0,1,4),true,(71611/200000)⟩⟩,
   .regular ⟨.polynomial 40,[26, 8, 3],⟨areaIndex (0,2,4),true,(216921/500000)⟩⟩, .regular ⟨.polynomial 41,[431, 3, 39],⟨areaIndex (0,3,7),true,(2589/8000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(2589/8000)⟩, ⟨areaIndex (0,2,4),true,(216921/500000)⟩, ⟨areaIndex (0,1,4),true,(71611/200000)⟩,
   ⟨areaIndex (0,1,3),true,(456383/1000000)⟩, ⟨areaIndex (0,7,8),true,(99473/1000000)⟩, ⟨areaIndex (2,4,8),true,(64437/500000)⟩,
   ⟨areaIndex (1,4,7),true,(203763/1000000)⟩, ⟨areaIndex (4,7,9),true,(97079/1000000)⟩, ⟨areaIndex (1,3,8),true,(97547/500000)⟩,
   ⟨areaIndex (3,4,7),true,(13173/100000)⟩, ⟨areaIndex (0,4,8),true,(48383/500000)⟩, ⟨areaIndex (2,5,8),true,(160271/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 42,[10, 423, 12],⟨areaIndex (0,4,9),true,(63629/200000)⟩⟩, .regular ⟨.polynomial 43,[416, 14, 38],⟨areaIndex (1,4,5),true,(387251/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 416, 9],⟨areaIndex (1,4,9),true,(196921/500000)⟩⟩, .regular ⟨.polynomial 19,[414, 410, 12],⟨areaIndex (2,3,4),true,(31773/100000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 15, 41],⟨areaIndex (2,4,5),true,(41801/100000)⟩⟩, .regular ⟨.polynomial 45,[0],⟨areaIndex (2,4,9),false,(58199/100000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(68227/100000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(58199/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[401, 423, 18, 37, 34, 430, 4],⟨areaIndex (2,3,8),true,(342723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[402, 424, 19, 38, 27, 430, 416],⟨areaIndex (2,7,8),true,(52203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[403, 425, 20, 39, 10, 428, 19],⟨areaIndex (3,7,8),true,(131191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[404, 426, 21, 40, 34, 428, 411],⟨areaIndex (3,8,9),true,(14821/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(14821/100000)⟩, ⟨areaIndex (3,7,8),true,(131191/1000000)⟩, ⟨areaIndex (2,7,8),true,(52203/500000)⟩,
   ⟨areaIndex (2,3,8),true,(342723/1000000)⟩, ⟨areaIndex (2,3,4),false,(58199/100000)⟩, ⟨areaIndex (2,4,5),false,(68227/100000)⟩,
   ⟨areaIndex (2,4,9),false,(58199/100000)⟩, ⟨areaIndex (2,4,5),true,(41801/100000)⟩, ⟨areaIndex (2,3,4),true,(31773/100000)⟩,
   ⟨areaIndex (1,4,9),true,(196921/500000)⟩, ⟨areaIndex (1,4,5),true,(387251/1000000)⟩, ⟨areaIndex (0,4,9),true,(63629/200000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[404, 3, 444, 40, 26, 37],⟨areaIndex (3,5,8),true,(115563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[46, 2, 17, 445, 443, 415, 32],⟨areaIndex (4,5,8),true,(16111/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[403, 425, 432, 435, 429, 19, 415],⟨areaIndex (4,7,8),true,(97853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 24, 422, 426, 459, 18, 17],⟨areaIndex (0,1,7),true,(96711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 25, 423, 427, 42, 17],⟨areaIndex (0,2,7),true,(22861/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[9, 26, 424, 428, 409, 452],⟨areaIndex (0,3,7),false,(293703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 27, 425, 429, 381, 437, 16],⟨areaIndex (1,5,7),true,(7057/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 28, 426, 430, 381, 421],⟨areaIndex (3,5,7),false,(150567/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[14, 27, 424, 427, 47, 435, 41],⟨areaIndex (1,7,8),true,(71053/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 417, 10, 8, 24, 463, 5],⟨areaIndex (0,1,8),true,(168381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 418, 11, 9, 48, 37, 5],⟨areaIndex (0,2,8),true,(104143/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 419, 12, 10, 445, 386, 444],⟨areaIndex (1,2,8),true,(162237/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(162237/1000000)⟩, ⟨areaIndex (0,2,8),true,(104143/500000)⟩, ⟨areaIndex (0,1,8),true,(168381/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(71053/500000)⟩, ⟨areaIndex (3,5,7),false,(150567/250000)⟩, ⟨areaIndex (1,5,7),true,(7057/20000)⟩,
   ⟨areaIndex (0,3,7),false,(293703/500000)⟩, ⟨areaIndex (0,2,7),true,(22861/125000)⟩, ⟨areaIndex (0,1,7),true,(96711/500000)⟩,
   ⟨areaIndex (4,7,8),true,(97853/1000000)⟩, ⟨areaIndex (4,5,8),true,(16111/125000)⟩, ⟨areaIndex (3,5,8),true,(115563/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 23,[28, 14],⟨areaIndex (0,2,3),true,(710729/1000000)⟩⟩, .regular ⟨.polynomial 24,[15, 421],⟨areaIndex (2,3,5),true,(11004/15625)⟩⟩,
   .regular ⟨.polynomial 26,[3, 36, 31],⟨areaIndex (0,2,4),true,(216963/500000)⟩⟩, .regular ⟨.polynomial 27,[459, 450, 15],⟨areaIndex (0,3,9),true,(33421/100000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 442, 423],⟨areaIndex (1,8,9),true,(164053/500000)⟩⟩, .regular ⟨.polynomial 47,[34, 40, 15],⟨areaIndex (2,4,5),true,(418033/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 15, 426],⟨areaIndex (4,5,7),true,(319741/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 438, 4, 442, 23],⟨areaIndex (0,2,7),true,(182911/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 439, 443, 2, 24],⟨areaIndex (2,5,7),true,(179337/1000000)⟩⟩, .regular ⟨.polynomial 31,[47, 24, 465, 7, 425],⟨areaIndex (3,5,8),true,(57783/500000)⟩⟩,
   .regular ⟨.polynomial 48,[476, 8, 48, 397, 422],⟨areaIndex (0,2,5),true,(48541/500000)⟩⟩, .regular ⟨.polynomial 33,[0, 437, 465, 9, 28],⟨areaIndex (0,3,5),true,(10923/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(10923/100000)⟩, ⟨areaIndex (0,2,5),true,(48541/500000)⟩, ⟨areaIndex (3,5,8),true,(57783/500000)⟩,
   ⟨areaIndex (2,5,7),true,(179337/1000000)⟩, ⟨areaIndex (0,2,7),true,(182911/1000000)⟩, ⟨areaIndex (4,5,7),true,(319741/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(418033/1000000)⟩, ⟨areaIndex (1,8,9),true,(164053/500000)⟩, ⟨areaIndex (0,3,9),true,(33421/100000)⟩,
   ⟨areaIndex (0,2,4),true,(216963/500000)⟩, ⟨areaIndex (2,3,5),true,(11004/15625)⟩, ⟨areaIndex (0,2,3),true,(710729/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 34,[455, 432, 17, 2, 16],⟨areaIndex (1,5,8),true,(165437/1000000)⟩⟩, .regular ⟨.polynomial 35,[452, 9, 8, 472, 34, 469, 431],⟨areaIndex (4,8,9),true,(128399/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 470, 434, 13, 28, 2, 20],⟨areaIndex (2,5,8),true,(40083/250000)⟩⟩, .regular ⟨.polynomial 49,[35, 465, 441, 16, 9, 471, 401],⟨areaIndex (0,4,8),true,(48399/500000)⟩⟩,
   .regular ⟨.polynomial 9,[36, 464, 447, 12, 451, 39, 431],⟨areaIndex (3,4,7),true,(32939/250000)⟩⟩, .regular ⟨.polynomial 50,[37, 4, 443, 17, 15, 456, 34],⟨areaIndex (1,3,8),true,(97577/500000)⟩⟩,
   .regular ⟨.polynomial 37,[464, 28, 16, 457, 405, 443, 430],⟨areaIndex (2,4,8),true,(128883/1000000)⟩⟩, .regular ⟨.polynomial 38,[18, 439, 7, 33, 8, 32, 405],⟨areaIndex (0,7,8),true,(99491/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[22, 476, 2],⟨areaIndex (0,1,3),true,(91307/200000)⟩⟩, .regular ⟨.polynomial 52,[23, 5, 460],⟨areaIndex (0,1,4),true,(358179/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 6, 3],⟨areaIndex (0,2,4),true,(433967/1000000)⟩⟩, .regular ⟨.polynomial 41,[479, 3, 36],⟨areaIndex (0,3,7),true,(161841/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(161841/500000)⟩, ⟨areaIndex (0,2,4),true,(433967/1000000)⟩, ⟨areaIndex (0,1,4),true,(358179/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(91307/200000)⟩, ⟨areaIndex (0,7,8),true,(99491/1000000)⟩, ⟨areaIndex (2,4,8),true,(128883/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(97577/500000)⟩, ⟨areaIndex (3,4,7),true,(32939/250000)⟩, ⟨areaIndex (0,4,8),true,(48399/500000)⟩,
   ⟨areaIndex (2,5,8),true,(40083/250000)⟩, ⟨areaIndex (4,8,9),true,(128399/1000000)⟩, ⟨areaIndex (1,5,8),true,(165437/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 42,[8, 471, 10],⟨areaIndex (0,4,9),true,(318197/1000000)⟩⟩, .regular ⟨.polynomial 43,[464, 12, 35],⟨areaIndex (1,4,5),true,(15493/40000)⟩⟩,
   .regular ⟨.polynomial 19,[461, 457, 9],⟨areaIndex (2,3,4),true,(79439/250000)⟩⟩, .regular ⟨.polynomial 44,[8, 12, 37],⟨areaIndex (2,4,5),true,(418103/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[1],⟨areaIndex (2,4,5),false,(170561/250000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (2,3,4),false,(581897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[447, 469, 14, 32, 29, 476, 3],⟨areaIndex (2,3,8),true,(342743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[448, 470, 15, 33, 23, 476, 462],⟨areaIndex (2,7,8),true,(104419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[449, 471, 16, 34, 8, 474, 15],⟨areaIndex (3,7,8),true,(131209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[450, 472, 17, 35, 29, 474, 457],⟨areaIndex (3,8,9),true,(74111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[450, 3, 490, 35, 22, 32],⟨areaIndex (3,5,8),true,(57787/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[41, 2, 15, 491, 489, 461, 28],⟨areaIndex (4,5,8),true,(64449/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(64449/500000)⟩, ⟨areaIndex (3,5,8),true,(57787/500000)⟩, ⟨areaIndex (3,8,9),true,(74111/500000)⟩,
   ⟨areaIndex (3,7,8),true,(131209/1000000)⟩, ⟨areaIndex (2,7,8),true,(104419/1000000)⟩, ⟨areaIndex (2,3,8),true,(342743/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(581897/1000000)⟩, ⟨areaIndex (2,4,5),false,(170561/250000)⟩, ⟨areaIndex (2,4,5),true,(418103/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(79439/250000)⟩, ⟨areaIndex (1,4,5),true,(15493/40000)⟩, ⟨areaIndex (0,4,9),true,(318197/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 19, 467, 471, 504, 15, 14],⟨areaIndex (0,1,7),true,(96741/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 20, 468, 472, 36, 14],⟨areaIndex (0,2,7),true,(182947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 21, 469, 473, 454, 497],⟨areaIndex (0,3,7),false,(587357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 22, 470, 474, 426, 482, 13],⟨areaIndex (1,5,7),true,(176437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 23, 471, 475, 426, 466],⟨areaIndex (3,5,7),false,(30111/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 461, 8, 6, 20, 507, 4],⟨areaIndex (0,1,8),true,(21053/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 462, 9, 7, 41, 31, 4],⟨areaIndex (0,2,8),true,(8333/40000)⟩⟩, .regular ⟨.polynomial 23,[23, 11],⟨areaIndex (0,2,3),true,(17769/25000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 464],⟨areaIndex (2,3,5),true,(704269/1000000)⟩⟩, .regular ⟨.polynomial 53,[8, 493, 483],⟨areaIndex (0,1,9),true,(189741/500000)⟩⟩,
   .regular ⟨.polynomial 27,[502, 493, 12],⟨areaIndex (0,3,9),true,(167111/500000)⟩⟩, .regular ⟨.polynomial 47,[28, 32, 11],⟨areaIndex (2,4,5),true,(418113/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(418113/1000000)⟩, ⟨areaIndex (0,3,9),true,(167111/500000)⟩, ⟨areaIndex (0,1,9),true,(189741/500000)⟩,
   ⟨areaIndex (2,3,5),true,(704269/1000000)⟩, ⟨areaIndex (0,2,3),true,(17769/25000)⟩, ⟨areaIndex (0,2,8),true,(8333/40000)⟩,
   ⟨areaIndex (0,1,8),true,(21053/125000)⟩, ⟨areaIndex (3,5,7),false,(30111/50000)⟩, ⟨areaIndex (1,5,7),true,(176437/500000)⟩,
   ⟨areaIndex (0,3,7),false,(587357/1000000)⟩, ⟨areaIndex (0,2,7),true,(182947/1000000)⟩, ⟨areaIndex (0,1,7),true,(96741/500000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 6,[3, 479, 483, 0, 18],⟨areaIndex (2,5,7),true,(179381/1000000)⟩⟩, .regular ⟨.polynomial 31,[37, 18, 505, 4, 465],⟨areaIndex (3,5,8),true,(14447/125000)⟩⟩,
   .regular ⟨.polynomial 48,[516, 5, 38, 437, 462],⟨areaIndex (0,2,5),true,(1517/15625)⟩⟩, .regular ⟨.polynomial 33,[0, 477, 505, 6, 22],⟨areaIndex (0,3,5),true,(27309/250000)⟩⟩,
   .regular ⟨.polynomial 34,[495, 472, 12, 2, 11],⟨areaIndex (1,5,8),true,(8273/50000)⟩⟩, .regular ⟨.polynomial 8,[4, 509, 473, 9, 21, 1, 14],⟨areaIndex (2,5,8),true,(160361/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[27, 504, 480, 11, 6, 510, 440],⟨areaIndex (0,4,8),true,(96813/1000000)⟩⟩, .regular ⟨.polynomial 9,[28, 503, 486, 8, 490, 30, 470],⟨areaIndex (3,4,7),true,(16471/125000)⟩⟩,
   .regular ⟨.polynomial 37,[502, 20, 11, 495, 443, 481, 468],⟨areaIndex (2,4,8),true,(16111/125000)⟩⟩, .regular ⟨.polynomial 38,[13, 477, 5, 25, 6, 24, 443],⟨areaIndex (0,7,8),true,(99499/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[514, 0, 25],⟨areaIndex (0,3,7),true,(80927/250000)⟩⟩, .regular ⟨.polynomial 43,[498, 6, 23],⟨areaIndex (1,4,5),true,(193679/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(193679/500000)⟩, ⟨areaIndex (0,3,7),true,(80927/250000)⟩, ⟨areaIndex (0,7,8),true,(99499/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(16111/125000)⟩, ⟨areaIndex (3,4,7),true,(16471/125000)⟩, ⟨areaIndex (0,4,8),true,(96813/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(160361/1000000)⟩, ⟨areaIndex (1,5,8),true,(8273/50000)⟩, ⟨areaIndex (0,3,5),true,(27309/250000)⟩,
   ⟨areaIndex (0,2,5),true,(1517/15625)⟩, ⟨areaIndex (3,5,8),true,(14447/125000)⟩, ⟨areaIndex (2,5,7),true,(179381/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 19,[495, 491, 4],⟨areaIndex (2,3,4),true,(39721/125000)⟩⟩, .regular ⟨.polynomial 44,[4, 7, 25],⟨areaIndex (2,4,5),true,(418147/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[0],⟨areaIndex (2,3,4),false,(581853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[480, 502, 8, 21, 19, 509, 2],⟨areaIndex (2,3,8),true,(342751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[481, 503, 9, 22, 5, 506, 8],⟨areaIndex (3,7,8),true,(131217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[481, 1, 521, 22, 13, 20],⟨areaIndex (3,5,8),true,(115579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[3, 10, 497, 501, 453, 509, 6],⟨areaIndex (1,5,7),true,(70577/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 11, 498, 502, 453, 493],⟨areaIndex (3,5,7),false,(602197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[0, 488, 3, 2, 511, 1],⟨areaIndex (1,5,8),true,(16547/100000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(16547/100000)⟩, ⟨areaIndex (3,5,7),false,(602197/1000000)⟩, ⟨areaIndex (1,5,7),true,(70577/200000)⟩,
   ⟨areaIndex (3,5,8),true,(115579/1000000)⟩, ⟨areaIndex (3,7,8),true,(131217/1000000)⟩, ⟨areaIndex (2,3,8),true,(342751/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(581853/1000000)⟩, ⟨areaIndex (2,4,5),true,(418147/1000000)⟩, ⟨areaIndex (2,3,4),true,(39721/125000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(189741/500000)⟩, ⟨areaIndex (0,2,3),true,(17769/25000)⟩,
   ⟨areaIndex (0,3,7),true,(80927/250000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(167111/500000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(193679/500000)⟩,
   ⟨areaIndex (1,5,8),true,(16547/100000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(39721/125000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(342751/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩]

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
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpppmStage1
