module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmppppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(16677/25000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((452783/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(132791/200000)), ((119863/1000000),(572801/1000000)), ((45827/200000),(907/1000)), ((28071/100000),(442847/500000)), ((71/100),(1)), ((119863/1000000),(65497/100000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(21791221/25000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(16564377/25000000)⟩, ⟨areaIndex (0,2,8),false,(398883317139/500000000000)⟩, ⟨areaIndex (0,1,9),false,(13316000671/20000000000)⟩,
   ⟨areaIndex (0,1,4),false,(245142993/312500000)⟩, ⟨areaIndex (0,1,3),false,(10107481143/12500000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (21791221/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (16564377/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (398883317139/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (13316000671/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (245142993/312500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (10107481143/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 0 3 1 4 5 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 0 7 2 3 5 9

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 4 2 3 5 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 5 1 3 4 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 4 7 1 2 3 5

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 7 9 0 1 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,1,3,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,2,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,3,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,4,5,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,5,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,2,8) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,2,9) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,3,4) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,4,5) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,4,9) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (2,5,8) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (2,5,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (3,4,7) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (4,7,9) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 0 8 2 3 5 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 1 7 2 4 5 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 2 5 0 3 4 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 3 5 1 2 4 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,1,4,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,4,8,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,4,5,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,3,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 4 0 3 5 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 5 0 4 7 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 3 5 0 2 4 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,1,7,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,3,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,5,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,1,4) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,4,9) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨0,1,4,7,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,5,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[60, 22, 53, 33, 7],⟨areaIndex (2,3,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 1,[61, 22, 56, 33, 4],⟨areaIndex (0,3,9),true,(107507/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 25, 40, 31, 5],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 3,[40, 57, 0, 59, 39, 58, 16],⟨areaIndex (4,5,7),true,(48259/500000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 50, 25, 63, 36, 53, 5],⟨areaIndex (0,3,7),true,(14217/125000)⟩⟩, .regular ⟨.polynomial 5,[38, 41, 28, 49, 34, 44, 9],⟨areaIndex (2,3,7),true,(33019/250000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 35, 31, 49, 42, 39, 8],⟨areaIndex (1,3,7),true,(33019/250000)⟩⟩, .regular ⟨.polynomial 7,[52, 3, 40, 43, 50, 32, 12],⟨areaIndex (2,4,7),true,(25113/250000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 54, 63, 42, 70, 28, 21],⟨areaIndex (5,7,9),true,(30651/250000)⟩⟩, .regular ⟨.polynomial 9,[70, 4, 2],⟨areaIndex (0,1,3),true,(84703/250000)⟩⟩,
   .regular ⟨.polynomial 10,[69, 5, 4],⟨areaIndex (0,2,3),true,(84703/250000)⟩⟩, .regular ⟨.polynomial 11,[10, 42, 35],⟨areaIndex (2,3,4),true,(72203/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(72203/250000)⟩, ⟨areaIndex (0,2,3),true,(84703/250000)⟩, ⟨areaIndex (0,1,3),true,(84703/250000)⟩,
   ⟨areaIndex (5,7,9),true,(30651/250000)⟩, ⟨areaIndex (2,4,7),true,(25113/250000)⟩, ⟨areaIndex (1,3,7),true,(33019/250000)⟩,
   ⟨areaIndex (2,3,7),true,(33019/250000)⟩, ⟨areaIndex (0,3,7),true,(14217/125000)⟩, ⟨areaIndex (4,5,7),true,(48259/500000)⟩,
   ⟨areaIndex (1,5,7),true,(93731/1000000)⟩, ⟨areaIndex (0,3,9),true,(107507/1000000)⟩, ⟨areaIndex (2,3,8),true,(25703/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[4, 41, 8],⟨areaIndex (2,4,5),true,(28997/100000)⟩⟩, .regular ⟨.polynomial 13,[42, 40, 4],⟨areaIndex (2,5,9),true,(77151/250000)⟩⟩,
   .regular ⟨.polynomial 14,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 14,[48],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 15,[4],⟨areaIndex (2,4,5),false,(177797/250000)⟩⟩, .regular ⟨.polynomial 15,[4],⟨areaIndex (2,3,4),false,(71003/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[30, 54, 69, 79, 76, 59, 49],⟨areaIndex (2,7,8),true,(2301/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[31, 55, 70, 80, 76, 59, 49],⟨areaIndex (2,7,9),true,(137101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[30, 1, 67, 79, 18, 52, 39],⟨areaIndex (3,7,9),true,(23773/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[30, 1, 67, 80, 76, 54, 42],⟨areaIndex (3,5,7),true,(1349/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[31, 2, 68, 81, 75, 21, 41],⟨areaIndex (3,7,8),true,(94377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[32, 3, 69, 82, 75, 10, 41],⟨areaIndex (4,5,7),true,(73377/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(73377/500000)⟩, ⟨areaIndex (3,7,8),true,(94377/1000000)⟩, ⟨areaIndex (3,5,7),true,(1349/4000)⟩,
   ⟨areaIndex (3,7,9),true,(23773/250000)⟩, ⟨areaIndex (2,7,9),true,(137101/1000000)⟩, ⟨areaIndex (2,7,8),true,(2301/20000)⟩,
   ⟨areaIndex (2,3,4),false,(71003/100000)⟩, ⟨areaIndex (2,4,5),false,(177797/250000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,5,9),true,(77151/250000)⟩, ⟨areaIndex (2,4,5),true,(28997/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[33, 4, 70, 83, 72, 52, 38],⟨areaIndex (5,7,8),true,(119107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[33, 49, 75, 78, 71, 4, 41],⟨areaIndex (7,8,9),true,(113607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[33, 48, 74, 79, 15, 59],⟨areaIndex (2,3,8),true,(27283/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[34, 49, 75, 80, 84, 59, 13],⟨areaIndex (2,8,9),true,(27087/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[32, 4, 25, 64, 73, 16, 61],⟨areaIndex (2,3,7),true,(8861/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 53, 60, 2, 71, 22, 65],⟨areaIndex (1,7,8),true,(49059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 8, 59, 1, 93, 20, 92],⟨areaIndex (0,1,7),true,(29551/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[16, 9, 60, 2, 13, 15],⟨areaIndex (3,4,7),false,(558283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[17, 10, 61, 3, 17],⟨areaIndex (3,5,7),false,(31839/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[18, 55, 61, 6, 18],⟨areaIndex (2,5,8),false,(176217/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[0, 9, 15, 63, 66, 55, 53],⟨areaIndex (3,7,9),true,(123359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 52, 12, 59, 90, 87, 84],⟨areaIndex (0,5,8),true,(7749/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(7749/62500)⟩, ⟨areaIndex (3,7,9),true,(123359/1000000)⟩, ⟨areaIndex (2,5,8),false,(176217/250000)⟩,
   ⟨areaIndex (3,5,7),false,(31839/50000)⟩, ⟨areaIndex (3,4,7),false,(558283/1000000)⟩, ⟨areaIndex (0,1,7),true,(29551/250000)⟩,
   ⟨areaIndex (1,7,8),true,(49059/500000)⟩, ⟨areaIndex (2,3,7),true,(8861/50000)⟩, ⟨areaIndex (2,8,9),true,(27087/200000)⟩,
   ⟨areaIndex (2,3,8),true,(27283/250000)⟩, ⟨areaIndex (7,8,9),true,(113607/1000000)⟩, ⟨areaIndex (5,7,8),true,(119107/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 11, 13, 58, 74, 29],⟨areaIndex (1,3,8),true,(61073/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[37, 51, 56, 59, 32, 86, 83],⟨areaIndex (0,7,8),true,(11921/125000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 15],⟨areaIndex (1,3,5),true,(139869/200000)⟩⟩, .regular ⟨.polynomial 17,[20, 16],⟨areaIndex (2,3,5),true,(716277/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[99, 2, 21],⟨areaIndex (0,2,8),true,(151709/500000)⟩⟩, .regular ⟨.polynomial 19,[100, 87, 21],⟨areaIndex (0,2,9),true,(323101/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[95, 6, 64],⟨areaIndex (0,3,5),true,(9687/31250)⟩⟩, .regular ⟨.polynomial 21,[6, 78, 67],⟨areaIndex (1,3,4),true,(154073/500000)⟩⟩,
   .regular ⟨.polynomial 22,[36, 73, 20],⟨areaIndex (2,4,5),true,(170103/500000)⟩⟩, .regular ⟨.polynomial 23,[76, 17, 60],⟨areaIndex (2,4,9),true,(64287/200000)⟩⟩,
   .regular ⟨.polynomial 24,[75, 27, 21],⟨areaIndex (2,5,8),true,(327157/1000000)⟩⟩, .regular ⟨.polynomial 25,[76, 27, 38],⟨areaIndex (2,5,9),true,(70541/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(70541/200000)⟩, ⟨areaIndex (2,5,8),true,(327157/1000000)⟩, ⟨areaIndex (2,4,9),true,(64287/200000)⟩,
   ⟨areaIndex (2,4,5),true,(170103/500000)⟩, ⟨areaIndex (1,3,4),true,(154073/500000)⟩, ⟨areaIndex (0,3,5),true,(9687/31250)⟩,
   ⟨areaIndex (0,2,9),true,(323101/1000000)⟩, ⟨areaIndex (0,2,8),true,(151709/500000)⟩, ⟨areaIndex (2,3,5),true,(716277/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(139869/200000)⟩, ⟨areaIndex (0,7,8),true,(11921/125000)⟩, ⟨areaIndex (1,3,8),true,(61073/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[72, 25, 65],⟨areaIndex (3,4,7),true,(280377/1000000)⟩⟩, .regular ⟨.polynomial 27,[66, 64, 23],⟨areaIndex (4,7,9),true,(299607/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 27, 21, 72, 17],⟨areaIndex (2,3,8),true,(132041/1000000)⟩⟩, .regular ⟨.polynomial 29,[113, 11, 8, 94, 56],⟨areaIndex (0,2,5),true,(96389/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[95, 30, 13, 81, 37],⟨areaIndex (1,5,7),true,(6643/62500)⟩⟩, .regular ⟨.polynomial 4,[13, 99, 74, 112, 85, 102, 54],⟨areaIndex (0,3,7),true,(7257/62500)⟩⟩,
   .regular ⟨.polynomial 30,[75, 13, 6, 107, 86, 18, 39],⟨areaIndex (0,8,9),true,(142211/1000000)⟩⟩, .regular ⟨.polynomial 31,[73, 97, 7, 91, 9, 2, 38],⟨areaIndex (1,7,9),true,(26129/200000)⟩⟩,
   .regular ⟨.polynomial 32,[112, 85, 7, 4, 2, 11, 41],⟨areaIndex (0,4,7),true,(25489/250000)⟩⟩, .regular ⟨.polynomial 6,[13, 86, 8, 100, 93, 17, 40],⟨areaIndex (1,3,7),true,(2666/15625)⟩⟩,
   .regular ⟨.polynomial 33,[102, 36, 94, 18, 100, 84, 63],⟨areaIndex (2,4,7),true,(21537/200000)⟩⟩, .regular ⟨.polynomial 8,[20, 105, 16, 3, 121, 24, 72],⟨areaIndex (5,7,9),true,(72353/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(72353/500000)⟩, ⟨areaIndex (2,4,7),true,(21537/200000)⟩, ⟨areaIndex (1,3,7),true,(2666/15625)⟩,
   ⟨areaIndex (0,4,7),true,(25489/250000)⟩, ⟨areaIndex (1,7,9),true,(26129/200000)⟩, ⟨areaIndex (0,8,9),true,(142211/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(7257/62500)⟩, ⟨areaIndex (1,5,7),true,(6643/62500)⟩, ⟨areaIndex (0,2,5),true,(96389/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(132041/1000000)⟩, ⟨areaIndex (4,7,9),true,(299607/1000000)⟩, ⟨areaIndex (3,4,7),true,(280377/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 9,[29, 6, 2],⟨areaIndex (0,1,3),true,(20247/50000)⟩⟩, .regular ⟨.polynomial 34,[30, 4, 97],⟨areaIndex (0,1,4),true,(7829/25000)⟩⟩,
   .regular ⟨.polynomial 35,[112, 7, 77],⟨areaIndex (0,4,9),true,(328211/1000000)⟩⟩, .regular ⟨.polynomial 36,[99, 10, 39],⟨areaIndex (1,4,5),true,(173021/500000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 95, 88],⟨areaIndex (2,3,4),true,(318041/1000000)⟩⟩, .regular ⟨.polynomial 37,[50, 14, 87],⟨areaIndex (2,5,8),false,(681959/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 95, 42],⟨areaIndex (2,4,5),true,(347439/1000000)⟩⟩, .regular ⟨.polynomial 14,[27],⟨areaIndex (3,4,5),false,(283723/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (2,4,5),false,(681959/1000000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,4),false,(652561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[82, 106, 13, 39, 29, 111, 101],⟨areaIndex (2,7,8),true,(23589/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[83, 107, 14, 40, 29, 111, 25],⟨areaIndex (2,7,9),true,(1547/10000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(1547/10000)⟩, ⟨areaIndex (2,7,8),true,(23589/200000)⟩, ⟨areaIndex (2,3,4),false,(652561/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(681959/1000000)⟩, ⟨areaIndex (3,4,5),false,(283723/1000000)⟩, ⟨areaIndex (2,4,5),true,(347439/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(681959/1000000)⟩, ⟨areaIndex (2,3,4),true,(318041/1000000)⟩, ⟨areaIndex (1,4,5),true,(173021/500000)⟩,
   ⟨areaIndex (0,4,9),true,(328211/1000000)⟩, ⟨areaIndex (0,1,4),true,(7829/25000)⟩, ⟨areaIndex (0,1,3),true,(20247/50000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,0,4, true⟩,[83, 16, 118, 41, 10, 9],⟨areaIndex (0,4,7),true,(25503/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[84, 17, 119, 42, 125, 9, 91],⟨areaIndex (4,5,7),true,(161367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[83, 2, 120, 133, 31, 34, 95],⟨areaIndex (3,5,7),true,(347611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[84, 3, 121, 134, 128, 24, 94],⟨areaIndex (3,7,8),true,(98479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[85, 4, 122, 135, 40, 29, 90],⟨areaIndex (5,7,8),true,(1331/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[85, 101, 127, 130, 123, 42, 27],⟨areaIndex (7,8,9),true,(59481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[82, 4, 25, 114, 123, 13, 38],⟨areaIndex (2,3,7),true,(185883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 103, 110, 28, 121, 21, 115],⟨areaIndex (1,7,8),true,(52031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[65, 5, 109, 1, 143, 19, 142],⟨areaIndex (0,1,7),true,(24997/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 7, 110, 22, 11, 13],⟨areaIndex (3,4,7),false,(505329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 8, 111, 23, 67, 108],⟨areaIndex (3,5,7),false,(39213/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[17, 6, 12, 112, 115, 104, 102],⟨areaIndex (3,7,9),true,(7823/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(7823/62500)⟩, ⟨areaIndex (3,5,7),false,(39213/62500)⟩, ⟨areaIndex (3,4,7),false,(505329/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(24997/200000)⟩, ⟨areaIndex (1,7,8),true,(52031/500000)⟩, ⟨areaIndex (2,3,7),true,(185883/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(59481/500000)⟩, ⟨areaIndex (5,7,8),true,(1331/10000)⟩, ⟨areaIndex (3,7,8),true,(98479/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(347611/1000000)⟩, ⟨areaIndex (4,5,7),true,(161367/1000000)⟩, ⟨areaIndex (0,4,7),true,(25503/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 101, 8, 108, 41, 136, 133],⟨areaIndex (0,5,8),true,(132933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 102, 9, 109, 117, 39, 13],⟨areaIndex (2,8,9),true,(18609/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 9, 10, 108, 47, 28],⟨areaIndex (1,3,8),true,(135061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[87, 101, 106, 109, 33, 136, 133],⟨areaIndex (0,7,8),true,(2391/25000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 12],⟨areaIndex (1,3,5),true,(709391/1000000)⟩⟩, .regular ⟨.polynomial 17,[18, 13],⟨areaIndex (2,3,5),true,(361637/500000)⟩⟩,
   .regular ⟨.polynomial 38,[149, 17, 31],⟨areaIndex (0,2,4),true,(302697/1000000)⟩⟩, .regular ⟨.polynomial 18,[150, 3, 20],⟨areaIndex (0,2,8),true,(61317/200000)⟩⟩,
   .regular ⟨.polynomial 19,[151, 138, 20],⟨areaIndex (0,2,9),true,(3407/10000)⟩⟩, .regular ⟨.polynomial 20,[146, 8, 115],⟨areaIndex (0,3,5),true,(318933/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 129, 118],⟨areaIndex (1,3,4),true,(321061/1000000)⟩⟩, .regular ⟨.polynomial 22,[36, 124, 21],⟨areaIndex (2,4,5),true,(90513/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(90513/250000)⟩, ⟨areaIndex (1,3,4),true,(321061/1000000)⟩, ⟨areaIndex (0,3,5),true,(318933/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(3407/10000)⟩, ⟨areaIndex (0,2,8),true,(61317/200000)⟩, ⟨areaIndex (0,2,4),true,(302697/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(361637/500000)⟩, ⟨areaIndex (1,3,5),true,(709391/1000000)⟩, ⟨areaIndex (0,7,8),true,(2391/25000)⟩,
   ⟨areaIndex (1,3,8),true,(135061/1000000)⟩, ⟨areaIndex (2,8,9),true,(18609/125000)⟩, ⟨areaIndex (0,5,8),true,(132933/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[127, 10, 111],⟨areaIndex (2,4,9),true,(41859/125000)⟩⟩, .regular ⟨.polynomial 24,[126, 26, 20],⟨areaIndex (2,5,8),true,(68809/200000)⟩⟩,
   .regular ⟨.polynomial 25,[127, 26, 38],⟨areaIndex (2,5,9),true,(196203/500000)⟩⟩, .regular ⟨.polynomial 26,[123, 23, 116],⟨areaIndex (3,4,7),true,(284479/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[117, 115, 22],⟨areaIndex (4,7,9),true,(152481/500000)⟩⟩, .regular ⟨.polynomial 39,[146, 122, 12, 133, 86],⟨areaIndex (1,3,9),true,(20269/200000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 26, 23, 124, 19],⟨areaIndex (2,3,8),true,(141079/1000000)⟩⟩, .regular ⟨.polynomial 29,[165, 13, 9, 146, 108],⟨areaIndex (0,2,5),true,(97887/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[147, 29, 15, 133, 89],⟨areaIndex (1,5,7),true,(5419/50000)⟩⟩, .regular ⟨.polynomial 4,[15, 151, 126, 164, 137, 154, 106],⟨areaIndex (0,3,7),true,(116859/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[127, 14, 7, 159, 138, 21, 91],⟨areaIndex (0,8,9),true,(148173/1000000)⟩⟩, .regular ⟨.polynomial 31,[125, 149, 8, 143, 10, 2, 38],⟨areaIndex (1,7,9),true,(7239/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(7239/50000)⟩, ⟨areaIndex (0,8,9),true,(148173/1000000)⟩, ⟨areaIndex (0,3,7),true,(116859/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(5419/50000)⟩, ⟨areaIndex (0,2,5),true,(97887/1000000)⟩, ⟨areaIndex (2,3,8),true,(141079/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(20269/200000)⟩, ⟨areaIndex (4,7,9),true,(152481/500000)⟩, ⟨areaIndex (3,4,7),true,(284479/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(196203/500000)⟩, ⟨areaIndex (2,5,8),true,(68809/200000)⟩, ⟨areaIndex (2,4,9),true,(41859/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[14, 139, 130, 17, 161, 12, 38],⟨areaIndex (0,5,8),true,(140189/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 5, 155, 13, 46, 138, 110],⟨areaIndex (0,4,7),true,(53947/500000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 139, 10, 153, 146, 20, 41],⟨areaIndex (1,3,7),true,(45303/250000)⟩⟩, .regular ⟨.polynomial 42,[20, 133, 142, 17, 19, 137, 96],⟨areaIndex (0,4,8),true,(3807/40000)⟩⟩,
   .regular ⟨.polynomial 7,[157, 38, 22, 148, 155, 12, 117],⟨areaIndex (2,4,7),true,(109807/1000000)⟩⟩, .regular ⟨.polynomial 8,[24, 159, 19, 5, 175, 29, 126],⟨areaIndex (5,7,9),true,(15309/100000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 8, 3],⟨areaIndex (0,1,3),true,(26441/62500)⟩⟩, .regular ⟨.polynomial 34,[34, 5, 151],⟨areaIndex (0,1,4),true,(325879/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[35, 162, 8],⟨areaIndex (0,1,9),true,(72553/200000)⟩⟩, .regular ⟨.polynomial 44,[170, 8, 139],⟨areaIndex (0,3,5),true,(326189/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 11, 133],⟨areaIndex (0,4,9),true,(84087/250000)⟩⟩, .regular ⟨.polynomial 36,[155, 14, 45],⟨areaIndex (1,4,5),true,(362747/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(362747/1000000)⟩, ⟨areaIndex (0,4,9),true,(84087/250000)⟩, ⟨areaIndex (0,3,5),true,(326189/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(72553/200000)⟩, ⟨areaIndex (0,1,4),true,(325879/1000000)⟩, ⟨areaIndex (0,1,3),true,(26441/62500)⟩,
   ⟨areaIndex (5,7,9),true,(15309/100000)⟩, ⟨areaIndex (2,4,7),true,(109807/1000000)⟩, ⟨areaIndex (0,4,8),true,(3807/40000)⟩,
   ⟨areaIndex (1,3,7),true,(45303/250000)⟩, ⟨areaIndex (0,4,7),true,(53947/500000)⟩, ⟨areaIndex (0,5,8),true,(140189/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[15, 12, 6],⟨areaIndex (1,5,9),true,(13/32)⟩⟩, .regular ⟨.polynomial 11,[18, 152, 145],⟨areaIndex (2,3,4),true,(327079/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[107, 19, 144],⟨areaIndex (2,5,8),false,(672921/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 152, 49],⟨areaIndex (2,4,5),true,(182087/500000)⟩⟩,
   .regular ⟨.polynomial 14,[34],⟨areaIndex (3,4,5),false,(138363/500000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (2,4,5),false,(672921/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,4),false,(317913/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[139, 163, 17, 46, 34, 167, 30],⟨areaIndex (2,7,9),true,(80451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, true⟩,[139, 20, 174, 47, 12, 9],⟨areaIndex (0,4,7),true,(108659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[140, 21, 175, 48, 181, 9, 147],⟨areaIndex (4,5,7),true,(82797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[139, 2, 176, 189, 12, 40, 151],⟨areaIndex (3,5,7),true,(176409/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[140, 3, 177, 190, 184, 28, 150],⟨areaIndex (3,7,8),true,(24937/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(24937/250000)⟩, ⟨areaIndex (3,5,7),true,(176409/500000)⟩, ⟨areaIndex (4,5,7),true,(82797/500000)⟩,
   ⟨areaIndex (0,4,7),true,(108659/1000000)⟩, ⟨areaIndex (2,7,9),true,(80451/500000)⟩, ⟨areaIndex (2,3,4),false,(317913/500000)⟩,
   ⟨areaIndex (2,4,5),false,(672921/1000000)⟩, ⟨areaIndex (3,4,5),false,(138363/500000)⟩, ⟨areaIndex (2,4,5),true,(182087/500000)⟩,
   ⟨areaIndex (2,5,8),false,(672921/1000000)⟩, ⟨areaIndex (2,3,4),true,(327079/1000000)⟩, ⟨areaIndex (1,5,9),true,(13/32)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[141, 4, 178, 191, 23, 34, 146],⟨areaIndex (5,7,8),true,(8731/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[140, 155, 24, 186, 16, 31, 12],⟨areaIndex (1,8,9),true,(32237/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[139, 3, 29, 23, 139],⟨areaIndex (1,5,7),false,(456141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[139, 5, 30, 171, 180, 13, 45],⟨areaIndex (2,3,7),true,(94133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[140, 6, 31, 172, 177, 167, 38],⟨areaIndex (2,7,8),true,(119483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 161, 168, 34, 179, 26, 173],⟨areaIndex (1,7,8),true,(52951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[123, 7, 167, 2, 201, 23, 200],⟨areaIndex (0,1,7),true,(63421/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 9, 168, 26, 12, 14],⟨areaIndex (3,4,7),false,(97871/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 10, 169, 27, 125, 166],⟨areaIndex (3,5,7),false,(620793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[18, 8, 4, 170, 173, 162, 160],⟨areaIndex (3,7,9),true,(5041/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 159, 10, 166, 174, 45, 14],⟨areaIndex (2,8,9),true,(77603/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[2, 10, 11, 165, 54, 32],⟨areaIndex (1,3,8),true,(14113/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(14113/100000)⟩, ⟨areaIndex (2,8,9),true,(77603/500000)⟩, ⟨areaIndex (3,7,9),true,(5041/40000)⟩,
   ⟨areaIndex (3,5,7),false,(620793/1000000)⟩, ⟨areaIndex (3,4,7),false,(97871/200000)⟩, ⟨areaIndex (0,1,7),true,(63421/500000)⟩,
   ⟨areaIndex (1,7,8),true,(52951/500000)⟩, ⟨areaIndex (2,7,8),true,(119483/1000000)⟩, ⟨areaIndex (2,3,7),true,(94133/500000)⟩,
   ⟨areaIndex (1,5,7),false,(456141/1000000)⟩, ⟨areaIndex (1,8,9),true,(32237/200000)⟩, ⟨areaIndex (5,7,8),true,(8731/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[3, 11, 12, 166, 149, 9],⟨areaIndex (1,5,8),false,(75107/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[145, 159, 164, 167, 39, 194, 191],⟨areaIndex (0,7,8),true,(3829/40000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 14],⟨areaIndex (1,3,5),true,(57/80)⟩⟩, .regular ⟨.polynomial 17,[10, 15],⟨areaIndex (2,3,5),true,(726081/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 19, 184],⟨areaIndex (0,1,4),true,(328501/1000000)⟩⟩, .regular ⟨.polynomial 38,[208, 20, 36],⟨areaIndex (0,2,4),true,(155733/500000)⟩⟩,
   .regular ⟨.polynomial 18,[209, 4, 13],⟨areaIndex (0,2,8),true,(19263/62500)⟩⟩, .regular ⟨.polynomial 19,[210, 197, 23],⟨areaIndex (0,2,9),true,(173451/500000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 187, 176],⟨areaIndex (1,3,4),true,(32713/100000)⟩⟩, .regular ⟨.polynomial 47,[188, 19, 168],⟨areaIndex (1,4,9),true,(69437/200000)⟩⟩,
   .regular ⟨.polynomial 22,[41, 183, 24],⟨areaIndex (2,4,5),true,(368401/1000000)⟩⟩, .regular ⟨.polynomial 23,[186, 12, 170],⟨areaIndex (2,4,9),true,(170603/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(170603/500000)⟩, ⟨areaIndex (2,4,5),true,(368401/1000000)⟩, ⟨areaIndex (1,4,9),true,(69437/200000)⟩,
   ⟨areaIndex (1,3,4),true,(32713/100000)⟩, ⟨areaIndex (0,2,9),true,(173451/500000)⟩, ⟨areaIndex (0,2,8),true,(19263/62500)⟩,
   ⟨areaIndex (0,2,4),true,(155733/500000)⟩, ⟨areaIndex (0,1,4),true,(328501/1000000)⟩, ⟨areaIndex (2,3,5),true,(726081/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(57/80)⟩, ⟨areaIndex (0,7,8),true,(3829/40000)⟩, ⟨areaIndex (1,5,8),false,(75107/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 24,[185, 19, 23],⟨areaIndex (2,5,8),true,(352179/1000000)⟩⟩, .regular ⟨.polynomial 25,[186, 29, 43],⟨areaIndex (2,5,9),true,(25437/62500)⟩⟩,
   .regular ⟨.polynomial 26,[182, 26, 175],⟨areaIndex (3,4,7),true,(71437/250000)⟩⟩, .regular ⟨.polynomial 48,[10, 205, 20, 40, 170],⟨areaIndex (0,4,7),true,(109963/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[223, 6, 11, 200, 171],⟨areaIndex (1,2,4),true,(4719/50000)⟩⟩, .regular ⟨.polynomial 39,[206, 182, 14, 193, 146],⟨areaIndex (1,3,9),true,(3177/31250)⟩⟩,
   .regular ⟨.polynomial 28,[14, 30, 26, 184, 21],⟨areaIndex (2,3,8),true,(144869/1000000)⟩⟩, .regular ⟨.polynomial 2,[206, 32, 16, 192, 148],⟨areaIndex (1,5,7),true,(109233/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 210, 185, 223, 196, 213, 165],⟨areaIndex (0,3,7),true,(117159/1000000)⟩⟩, .regular ⟨.polynomial 30,[186, 14, 7, 218, 197, 56, 150],⟨areaIndex (0,8,9),true,(2358/15625)⟩⟩,
   .regular ⟨.polynomial 31,[184, 208, 8, 202, 10, 2, 40],⟨areaIndex (1,7,9),true,(150193/1000000)⟩⟩, .regular ⟨.polynomial 40,[49, 198, 189, 17, 220, 12, 40],⟨areaIndex (0,5,8),true,(9197/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(9197/62500)⟩, ⟨areaIndex (1,7,9),true,(150193/1000000)⟩, ⟨areaIndex (0,8,9),true,(2358/15625)⟩,
   ⟨areaIndex (0,3,7),true,(117159/1000000)⟩, ⟨areaIndex (1,5,7),true,(109233/1000000)⟩, ⟨areaIndex (2,3,8),true,(144869/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(3177/31250)⟩, ⟨areaIndex (1,2,4),true,(4719/50000)⟩, ⟨areaIndex (0,4,7),true,(109963/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(71437/250000)⟩, ⟨areaIndex (2,5,9),true,(25437/62500)⟩, ⟨areaIndex (2,5,8),true,(352179/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 6,[15, 197, 9, 211, 204, 20, 42],⟨areaIndex (1,3,7),true,(23131/125000)⟩⟩, .regular ⟨.polynomial 42,[19, 191, 200, 51, 18, 195, 154],⟨areaIndex (0,4,8),true,(12123/125000)⟩⟩,
   .regular ⟨.polynomial 7,[215, 40, 22, 206, 213, 11, 175],⟨areaIndex (2,4,7),true,(110587/1000000)⟩⟩, .regular ⟨.polynomial 8,[24, 217, 53, 4, 233, 29, 184],⟨areaIndex (5,7,9),true,(157029/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 7, 3],⟨areaIndex (0,1,3),true,(429049/1000000)⟩⟩, .regular ⟨.polynomial 34,[34, 13, 209],⟨areaIndex (0,1,4),true,(65961/200000)⟩⟩,
   .regular ⟨.polynomial 43,[35, 220, 7],⟨areaIndex (0,1,9),true,(74007/200000)⟩⟩, .regular ⟨.polynomial 44,[228, 7, 197],⟨areaIndex (0,3,5),true,(10411/31250)⟩⟩,
   .regular ⟨.polynomial 35,[6, 10, 191],⟨areaIndex (0,4,9),true,(10653/31250)⟩⟩, .regular ⟨.polynomial 36,[213, 13, 47],⟨areaIndex (1,4,5),true,(367827/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 11, 6],⟨areaIndex (1,5,9),true,(83291/200000)⟩⟩, .regular ⟨.polynomial 11,[16, 210, 203],⟨areaIndex (2,3,4),true,(330869/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(330869/1000000)⟩, ⟨areaIndex (1,5,9),true,(83291/200000)⟩, ⟨areaIndex (1,4,5),true,(367827/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(10653/31250)⟩, ⟨areaIndex (0,3,5),true,(10411/31250)⟩, ⟨areaIndex (0,1,9),true,(74007/200000)⟩,
   ⟨areaIndex (0,1,4),true,(65961/200000)⟩, ⟨areaIndex (0,1,3),true,(429049/1000000)⟩, ⟨areaIndex (5,7,9),true,(157029/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(110587/1000000)⟩, ⟨areaIndex (0,4,8),true,(12123/125000)⟩, ⟨areaIndex (1,3,7),true,(23131/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 37,[165, 17, 202],⟨areaIndex (2,5,8),false,(669131/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 210, 51],⟨areaIndex (2,4,5),true,(369181/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[34],⟨areaIndex (3,4,5),false,(273919/1000000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (2,4,5),false,(669131/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,4),false,(630819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[197, 221, 25, 46, 33, 225, 29],⟨areaIndex (2,7,9),true,(81617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, true⟩,[197, 19, 232, 47, 12, 9],⟨areaIndex (0,4,7),true,(27753/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[198, 20, 233, 48, 239, 9, 205],⟨areaIndex (4,5,7),true,(166823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[197, 2, 234, 247, 12, 40, 209],⟨areaIndex (3,5,7),true,(355093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[198, 3, 235, 248, 242, 26, 208],⟨areaIndex (3,7,8),true,(2507/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[199, 4, 236, 249, 22, 33, 204],⟨areaIndex (5,7,8),true,(142719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[198, 213, 23, 244, 16, 29, 12],⟨areaIndex (1,8,9),true,(40821/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(40821/250000)⟩, ⟨areaIndex (5,7,8),true,(142719/1000000)⟩, ⟨areaIndex (3,7,8),true,(2507/25000)⟩,
   ⟨areaIndex (3,5,7),true,(355093/1000000)⟩, ⟨areaIndex (4,5,7),true,(166823/1000000)⟩, ⟨areaIndex (0,4,7),true,(27753/250000)⟩,
   ⟨areaIndex (2,7,9),true,(81617/500000)⟩, ⟨areaIndex (2,3,4),false,(630819/1000000)⟩, ⟨areaIndex (2,4,5),false,(669131/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(273919/1000000)⟩, ⟨areaIndex (2,4,5),true,(369181/1000000)⟩, ⟨areaIndex (2,5,8),false,(669131/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[198, 207, 26, 22, 255, 31, 232],⟨areaIndex (1,2,8),true,(23309/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[198, 4, 29, 24, 198],⟨areaIndex (1,5,7),false,(45003/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[198, 6, 30, 230, 1, 225, 37],⟨areaIndex (2,7,8),true,(60193/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[50, 4, 57, 31, 240, 47, 32],⟨areaIndex (2,3,7),true,(189809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 220, 227, 33, 238, 27, 232],⟨areaIndex (1,7,8),true,(10657/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[182, 8, 226, 1, 260, 24, 259],⟨areaIndex (0,1,7),true,(127457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 10, 227, 27, 13, 15],⟨areaIndex (3,4,7),false,(1513/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 11, 228, 28, 184, 225],⟨areaIndex (3,5,7),false,(123623/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[19, 9, 5, 229, 232, 221, 219],⟨areaIndex (3,7,9),true,(126463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 218, 11, 225, 233, 45, 15],⟨areaIndex (2,8,9),true,(157899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[2, 11, 12, 224, 55, 33],⟨areaIndex (1,3,8),true,(71717/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[3, 12, 13, 225, 208, 9],⟨areaIndex (1,5,8),false,(374131/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(374131/500000)⟩, ⟨areaIndex (1,3,8),true,(71717/500000)⟩, ⟨areaIndex (2,8,9),true,(157899/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(126463/1000000)⟩, ⟨areaIndex (3,5,7),false,(123623/200000)⟩, ⟨areaIndex (3,4,7),false,(1513/3125)⟩,
   ⟨areaIndex (0,1,7),true,(127457/1000000)⟩, ⟨areaIndex (1,7,8),true,(10657/100000)⟩, ⟨areaIndex (2,3,7),true,(189809/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(60193/500000)⟩, ⟨areaIndex (1,5,7),false,(45003/100000)⟩, ⟨areaIndex (1,2,8),true,(23309/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[204, 218, 223, 226, 39, 253, 250],⟨areaIndex (0,7,8),true,(95759/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 15],⟨areaIndex (1,3,5),true,(7137/10000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 16],⟨areaIndex (2,3,5),true,(181879/250000)⟩⟩, .regular ⟨.polynomial 46,[9, 20, 243],⟨areaIndex (0,1,4),true,(331469/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[267, 21, 37],⟨areaIndex (0,2,4),true,(314599/1000000)⟩⟩, .regular ⟨.polynomial 18,[268, 4, 14],⟨areaIndex (0,2,8),true,(61829/200000)⟩⟩,
   .regular ⟨.polynomial 19,[269, 256, 24],⟨areaIndex (0,2,9),true,(174617/500000)⟩⟩, .regular ⟨.polynomial 21,[8, 246, 235],⟨areaIndex (1,3,4),true,(164717/500000)⟩⟩,
   .regular ⟨.polynomial 47,[247, 20, 227],⟨areaIndex (1,4,9),true,(87321/250000)⟩⟩, .regular ⟨.polynomial 22,[42, 242, 25],⟨areaIndex (2,4,5),true,(37041/100000)⟩⟩,
   .regular ⟨.polynomial 23,[245, 12, 229],⟨areaIndex (2,4,9),true,(343899/1000000)⟩⟩, .regular ⟨.polynomial 24,[244, 20, 24],⟨areaIndex (2,5,8),true,(71221/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(71221/200000)⟩, ⟨areaIndex (2,4,9),true,(343899/1000000)⟩, ⟨areaIndex (2,4,5),true,(37041/100000)⟩,
   ⟨areaIndex (1,4,9),true,(87321/250000)⟩, ⟨areaIndex (1,3,4),true,(164717/500000)⟩, ⟨areaIndex (0,2,9),true,(174617/500000)⟩,
   ⟨areaIndex (0,2,8),true,(61829/200000)⟩, ⟨areaIndex (0,2,4),true,(314599/1000000)⟩, ⟨areaIndex (0,1,4),true,(331469/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(181879/250000)⟩, ⟨areaIndex (1,3,5),true,(7137/10000)⟩, ⟨areaIndex (0,7,8),true,(95759/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[245, 30, 44],⟨areaIndex (2,5,9),true,(413263/1000000)⟩⟩, .regular ⟨.polynomial 26,[241, 27, 234],⟨areaIndex (3,4,7),true,(7157/25000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 264, 20, 41, 229],⟨areaIndex (0,4,7),true,(111559/1000000)⟩⟩, .regular ⟨.polynomial 49,[282, 6, 11, 259, 230],⟨areaIndex (1,2,4),true,(5943/62500)⟩⟩,
   .regular ⟨.polynomial 39,[265, 241, 14, 252, 205],⟨areaIndex (1,3,9),true,(101787/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 31, 25, 243, 21],⟨areaIndex (2,3,8),true,(73293/500000)⟩⟩,
   .regular ⟨.polynomial 2,[265, 33, 16, 251, 207],⟨areaIndex (1,5,7),true,(109589/1000000)⟩⟩, .regular ⟨.polynomial 4,[16, 269, 244, 282, 255, 272, 224],⟨areaIndex (0,3,7),true,(1833/15625)⟩⟩,
   .regular ⟨.polynomial 30,[245, 14, 7, 277, 256, 56, 209],⟨areaIndex (0,8,9),true,(152557/1000000)⟩⟩, .regular ⟨.polynomial 31,[243, 267, 8, 261, 10, 2, 41],⟨areaIndex (1,7,9),true,(76269/500000)⟩⟩,
   .regular ⟨.polynomial 40,[50, 257, 248, 17, 279, 12, 41],⟨areaIndex (0,5,8),true,(18763/125000)⟩⟩, .regular ⟨.polynomial 6,[15, 256, 9, 270, 263, 20, 43],⟨areaIndex (1,3,7),true,(18669/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(18669/100000)⟩, ⟨areaIndex (0,5,8),true,(18763/125000)⟩, ⟨areaIndex (1,7,9),true,(76269/500000)⟩,
   ⟨areaIndex (0,8,9),true,(152557/1000000)⟩, ⟨areaIndex (0,3,7),true,(1833/15625)⟩, ⟨areaIndex (1,5,7),true,(109589/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(73293/500000)⟩, ⟨areaIndex (1,3,9),true,(101787/1000000)⟩, ⟨areaIndex (1,2,4),true,(5943/62500)⟩,
   ⟨areaIndex (0,4,7),true,(111559/1000000)⟩, ⟨areaIndex (3,4,7),true,(7157/25000)⟩, ⟨areaIndex (2,5,9),true,(413263/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 42,[19, 250, 259, 52, 18, 254, 213],⟨areaIndex (0,4,8),true,(24529/250000)⟩⟩, .regular ⟨.polynomial 33,[9, 40, 265, 22, 271, 255, 234],⟨areaIndex (2,4,7),true,(22233/200000)⟩⟩,
   .regular ⟨.polynomial 8,[24, 276, 54, 4, 292, 29, 243],⟨areaIndex (5,7,9),true,(159477/1000000)⟩⟩, .regular ⟨.polynomial 9,[33, 7, 3],⟨areaIndex (0,1,3),true,(431459/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[34, 13, 268],⟨areaIndex (0,1,4),true,(20751/62500)⟩⟩, .regular ⟨.polynomial 43,[35, 279, 7],⟨areaIndex (0,1,9),true,(74599/200000)⟩⟩,
   .regular ⟨.polynomial 44,[287, 7, 256],⟨areaIndex (0,3,5),true,(42013/125000)⟩⟩, .regular ⟨.polynomial 35,[6, 10, 250],⟨areaIndex (0,4,9),true,(343673/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[272, 13, 48],⟨areaIndex (1,4,5),true,(92353/250000)⟩⟩, .regular ⟨.polynomial 45,[14, 11, 6],⟨areaIndex (1,5,9),true,(105401/250000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 269, 262],⟨areaIndex (2,3,4),true,(166293/500000)⟩⟩, .regular ⟨.polynomial 37,[224, 17, 261],⟨areaIndex (2,5,8),false,(333707/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(333707/500000)⟩, ⟨areaIndex (2,3,4),true,(166293/500000)⟩, ⟨areaIndex (1,5,9),true,(105401/250000)⟩,
   ⟨areaIndex (1,4,5),true,(92353/250000)⟩, ⟨areaIndex (0,4,9),true,(343673/1000000)⟩, ⟨areaIndex (0,3,5),true,(42013/125000)⟩,
   ⟨areaIndex (0,1,9),true,(74599/200000)⟩, ⟨areaIndex (0,1,4),true,(20751/62500)⟩, ⟨areaIndex (0,1,3),true,(431459/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(159477/1000000)⟩, ⟨areaIndex (2,4,7),true,(22233/200000)⟩, ⟨areaIndex (0,4,8),true,(24529/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 12,[10, 269, 52],⟨areaIndex (2,4,5),true,(92747/250000)⟩⟩, .regular ⟨.polynomial 14,[34],⟨areaIndex (3,4,5),false,(68121/250000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (2,4,5),false,(333707/500000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,4),false,(157253/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[256, 280, 25, 46, 33, 284, 29],⟨areaIndex (2,7,9),true,(82071/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, true⟩,[256, 19, 291, 47, 12, 9],⟨areaIndex (0,4,7),true,(112167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[257, 20, 292, 48, 298, 9, 264],⟨areaIndex (4,5,7),true,(10451/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[256, 2, 293, 306, 12, 40, 268],⟨areaIndex (3,5,7),true,(3561/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[257, 3, 294, 307, 301, 26, 267],⟨areaIndex (3,7,8),true,(100521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[258, 4, 295, 308, 22, 33, 263],⟨areaIndex (5,7,8),true,(36019/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[257, 272, 23, 303, 16, 29, 12],⟨areaIndex (1,8,9),true,(164237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[257, 266, 26, 22, 314, 31, 291],⟨areaIndex (1,2,8),true,(93361/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(93361/1000000)⟩, ⟨areaIndex (1,8,9),true,(164237/1000000)⟩, ⟨areaIndex (5,7,8),true,(36019/250000)⟩,
   ⟨areaIndex (3,7,8),true,(100521/1000000)⟩, ⟨areaIndex (3,5,7),true,(3561/10000)⟩, ⟨areaIndex (4,5,7),true,(10451/62500)⟩,
   ⟨areaIndex (0,4,7),true,(112167/1000000)⟩, ⟨areaIndex (2,7,9),true,(82071/500000)⟩, ⟨areaIndex (2,3,4),false,(157253/250000)⟩,
   ⟨areaIndex (2,4,5),false,(333707/500000)⟩, ⟨areaIndex (3,4,5),false,(68121/250000)⟩, ⟨areaIndex (2,4,5),true,(92747/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[257, 4, 29, 24, 257],⟨areaIndex (1,5,7),false,(447381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[257, 6, 30, 289, 1, 284, 37],⟨areaIndex (2,7,8),true,(15103/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[50, 4, 57, 31, 299, 47, 32],⟨areaIndex (2,3,7),true,(95609/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 279, 286, 33, 297, 27, 291],⟨areaIndex (1,7,8),true,(26713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[241, 8, 285, 1, 319, 24, 318],⟨areaIndex (0,1,7),true,(15963/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[242, 9, 286, 2, 242],⟨areaIndex (2,3,7),false,(4579/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 11, 287, 28, 14, 16],⟨areaIndex (3,4,7),false,(24099/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[16, 12, 288, 29, 244, 285],⟨areaIndex (3,5,7),false,(308293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[20, 10, 6, 289, 292, 281, 279],⟨areaIndex (3,7,9),true,(7917/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 278, 12, 285, 306, 41, 303],⟨areaIndex (1,2,8),true,(18687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 279, 13, 286, 294, 47, 17],⟨areaIndex (2,8,9),true,(79527/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 13, 14, 285, 57, 35],⟨areaIndex (1,3,8),true,(144511/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(144511/1000000)⟩, ⟨areaIndex (2,8,9),true,(79527/500000)⟩, ⟨areaIndex (1,2,8),true,(18687/200000)⟩,
   ⟨areaIndex (3,7,9),true,(7917/62500)⟩, ⟨areaIndex (3,5,7),false,(308293/500000)⟩, ⟨areaIndex (3,4,7),false,(24099/50000)⟩,
   ⟨areaIndex (2,3,7),false,(4579/10000)⟩, ⟨areaIndex (0,1,7),true,(15963/125000)⟩, ⟨areaIndex (1,7,8),true,(26713/250000)⟩,
   ⟨areaIndex (2,3,7),true,(95609/500000)⟩, ⟨areaIndex (2,7,8),true,(15103/125000)⟩, ⟨areaIndex (1,5,7),false,(447381/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[4, 14, 15, 286, 269, 11],⟨areaIndex (1,5,8),false,(186719/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[265, 279, 284, 287, 41, 314, 311],⟨areaIndex (0,7,8),true,(95777/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 17],⟨areaIndex (1,3,5),true,(714223/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 18],⟨areaIndex (2,3,5),true,(145639/200000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 22, 304],⟨areaIndex (0,1,4),true,(332871/1000000)⟩⟩, .regular ⟨.polynomial 38,[328, 23, 39],⟨areaIndex (0,2,4),true,(79083/250000)⟩⟩,
   .regular ⟨.polynomial 18,[329, 4, 16],⟨areaIndex (0,2,8),true,(309601/1000000)⟩⟩, .regular ⟨.polynomial 19,[330, 317, 26],⟨areaIndex (0,2,9),true,(175071/500000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 307, 296],⟨areaIndex (1,3,4),true,(330511/1000000)⟩⟩, .regular ⟨.polynomial 47,[308, 22, 288],⟨areaIndex (1,4,9),true,(350237/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[44, 303, 27],⟨areaIndex (2,4,5),true,(371381/1000000)⟩⟩, .regular ⟨.polynomial 23,[306, 12, 290],⟨areaIndex (2,4,9),true,(172527/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(172527/500000)⟩, ⟨areaIndex (2,4,5),true,(371381/1000000)⟩, ⟨areaIndex (1,4,9),true,(350237/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(330511/1000000)⟩, ⟨areaIndex (0,2,9),true,(175071/500000)⟩, ⟨areaIndex (0,2,8),true,(309601/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(79083/250000)⟩, ⟨areaIndex (0,1,4),true,(332871/1000000)⟩, ⟨areaIndex (2,3,5),true,(145639/200000)⟩,
   ⟨areaIndex (1,3,5),true,(714223/1000000)⟩, ⟨areaIndex (0,7,8),true,(95777/1000000)⟩, ⟨areaIndex (1,5,8),false,(186719/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 24,[305, 22, 26],⟨areaIndex (2,5,8),true,(3579/10000)⟩⟩, .regular ⟨.polynomial 25,[306, 32, 46],⟨areaIndex (2,5,9),true,(416619/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[302, 29, 295],⟨areaIndex (3,4,7),true,(286521/1000000)⟩⟩, .regular ⟨.polynomial 48,[10, 325, 22, 43, 290],⟨areaIndex (0,4,7),true,(56207/500000)⟩⟩,
   .regular ⟨.polynomial 49,[343, 6, 11, 320, 291],⟨areaIndex (1,2,4),true,(95417/1000000)⟩⟩, .regular ⟨.polynomial 39,[326, 302, 14, 313, 266],⟨areaIndex (1,3,9),true,(1273/12500)⟩⟩,
   .regular ⟨.polynomial 28,[14, 33, 27, 304, 22],⟨areaIndex (2,3,8),true,(147557/1000000)⟩⟩, .regular ⟨.polynomial 50,[325, 35, 55, 312, 25],⟨areaIndex (1,5,7),true,(110241/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 330, 305, 343, 316, 333, 285],⟨areaIndex (0,3,7),true,(14673/125000)⟩⟩, .regular ⟨.polynomial 30,[306, 14, 7, 338, 317, 58, 270],⟨areaIndex (0,8,9),true,(30669/200000)⟩⟩,
   .regular ⟨.polynomial 31,[304, 328, 8, 322, 10, 2, 43],⟨areaIndex (1,7,9),true,(38481/250000)⟩⟩, .regular ⟨.polynomial 40,[52, 318, 309, 17, 340, 12, 43],⟨areaIndex (0,5,8),true,(37843/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(37843/250000)⟩, ⟨areaIndex (1,7,9),true,(38481/250000)⟩, ⟨areaIndex (0,8,9),true,(30669/200000)⟩,
   ⟨areaIndex (0,3,7),true,(14673/125000)⟩, ⟨areaIndex (1,5,7),true,(110241/1000000)⟩, ⟨areaIndex (2,3,8),true,(147557/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(1273/12500)⟩, ⟨areaIndex (1,2,4),true,(95417/1000000)⟩, ⟨areaIndex (0,4,7),true,(56207/500000)⟩,
   ⟨areaIndex (3,4,7),true,(286521/1000000)⟩, ⟨areaIndex (2,5,9),true,(416619/1000000)⟩, ⟨areaIndex (2,5,8),true,(3579/10000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 6,[15, 317, 9, 331, 324, 20, 45],⟨areaIndex (1,3,7),true,(187449/1000000)⟩⟩, .regular ⟨.polynomial 42,[19, 311, 320, 54, 18, 315, 274],⟨areaIndex (0,4,8),true,(98643/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 42, 326, 22, 332, 316, 295],⟨areaIndex (2,4,7),true,(27861/250000)⟩⟩, .regular ⟨.polynomial 8,[24, 337, 56, 4, 353, 30, 304],⟨areaIndex (5,7,9),true,(80347/500000)⟩⟩,
   .regular ⟨.polynomial 9,[35, 7, 3],⟨areaIndex (0,1,3),true,(432537/1000000)⟩⟩, .regular ⟨.polynomial 34,[36, 13, 329],⟨areaIndex (0,1,4),true,(166559/500000)⟩⟩,
   .regular ⟨.polynomial 43,[37, 340, 7],⟨areaIndex (0,1,9),true,(93657/250000)⟩⟩, .regular ⟨.polynomial 44,[348, 7, 317],⟨areaIndex (0,3,5),true,(84343/250000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 10, 311],⟨areaIndex (0,4,9),true,(86247/250000)⟩⟩, .regular ⟨.polynomial 36,[333, 13, 50],⟨areaIndex (1,4,5),true,(370457/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 11, 6],⟨areaIndex (1,5,9),true,(424859/1000000)⟩⟩, .regular ⟨.polynomial 11,[16, 330, 323],⟨areaIndex (2,3,4),true,(333557/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(333557/1000000)⟩, ⟨areaIndex (1,5,9),true,(424859/1000000)⟩, ⟨areaIndex (1,4,5),true,(370457/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(86247/250000)⟩, ⟨areaIndex (0,3,5),true,(84343/250000)⟩, ⟨areaIndex (0,1,9),true,(93657/250000)⟩,
   ⟨areaIndex (0,1,4),true,(166559/500000)⟩, ⟨areaIndex (0,1,3),true,(432537/1000000)⟩, ⟨areaIndex (5,7,9),true,(80347/500000)⟩,
   ⟨areaIndex (2,4,7),true,(27861/250000)⟩, ⟨areaIndex (0,4,8),true,(98643/1000000)⟩, ⟨areaIndex (1,3,7),true,(187449/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 37,[285, 17, 322],⟨areaIndex (2,5,8),false,(666443/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 330, 54],⟨areaIndex (2,4,5),true,(18583/50000)⟩⟩,
   .regular ⟨.polynomial 14,[34],⟨areaIndex (3,4,5),false,(54361/200000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (2,4,5),false,(666443/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,4),false,(31417/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[317, 341, 25, 48, 33, 345, 29],⟨areaIndex (2,7,9),true,(164517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, true⟩,[317, 19, 352, 49, 12, 9],⟨areaIndex (0,4,7),true,(1127/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[318, 20, 353, 50, 359, 9, 325],⟨areaIndex (4,5,7),true,(167431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[317, 2, 354, 367, 12, 40, 329],⟨areaIndex (3,5,7),true,(356543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[318, 3, 355, 368, 362, 26, 328],⟨areaIndex (3,7,8),true,(100657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[319, 4, 356, 369, 22, 33, 324],⟨areaIndex (5,7,8),true,(5787/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[318, 333, 23, 364, 16, 29, 12],⟨areaIndex (1,8,9),true,(41199/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(41199/250000)⟩, ⟨areaIndex (5,7,8),true,(5787/40000)⟩, ⟨areaIndex (3,7,8),true,(100657/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(356543/1000000)⟩, ⟨areaIndex (4,5,7),true,(167431/1000000)⟩, ⟨areaIndex (0,4,7),true,(1127/10000)⟩,
   ⟨areaIndex (2,7,9),true,(164517/1000000)⟩, ⟨areaIndex (2,3,4),false,(31417/50000)⟩, ⟨areaIndex (2,4,5),false,(666443/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(54361/200000)⟩, ⟨areaIndex (2,4,5),true,(18583/50000)⟩, ⟨areaIndex (2,5,8),false,(666443/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[317, 3, 28, 23, 317],⟨areaIndex (1,5,7),false,(446179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[317, 5, 29, 349, 51, 344, 36],⟨areaIndex (2,7,8),true,(121027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[49, 3, 58, 30, 359, 46, 31],⟨areaIndex (2,3,7),true,(191927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 339, 346, 32, 357, 26, 351],⟨areaIndex (1,7,8),true,(106979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[301, 7, 345, 1, 379, 23, 378],⟨areaIndex (0,1,7),true,(63907/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[302, 8, 346, 2, 302],⟨areaIndex (2,3,7),false,(457457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 10, 347, 27, 13, 15],⟨areaIndex (3,4,7),false,(481037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 11, 348, 28, 304, 345],⟨areaIndex (3,5,7),false,(615783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[19, 9, 6, 349, 352, 341, 339],⟨areaIndex (3,7,9),true,(126777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 338, 11, 345, 366, 40, 363],⟨areaIndex (1,2,8),true,(18701/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 339, 12, 346, 354, 46, 16],⟨areaIndex (2,8,9),true,(9973/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 12, 13, 345, 56, 34],⟨areaIndex (1,3,8),true,(72529/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(72529/500000)⟩, ⟨areaIndex (2,8,9),true,(9973/62500)⟩, ⟨areaIndex (1,2,8),true,(18701/200000)⟩,
   ⟨areaIndex (3,7,9),true,(126777/1000000)⟩, ⟨areaIndex (3,5,7),false,(615783/1000000)⟩, ⟨areaIndex (3,4,7),false,(481037/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(457457/1000000)⟩, ⟨areaIndex (0,1,7),true,(63907/500000)⟩, ⟨areaIndex (1,7,8),true,(106979/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(191927/1000000)⟩, ⟨areaIndex (2,7,8),true,(121027/1000000)⟩, ⟨areaIndex (1,5,7),false,(446179/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[4, 13, 14, 346, 329, 11],⟨areaIndex (1,5,8),false,(373079/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[325, 339, 344, 347, 40, 374, 371],⟨areaIndex (0,7,8),true,(19157/200000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 16],⟨areaIndex (1,3,5),true,(357243/500000)⟩⟩, .regular ⟨.polynomial 17,[13, 17],⟨areaIndex (2,3,5),true,(364267/500000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 21, 364],⟨areaIndex (0,1,4),true,(166757/500000)⟩⟩, .regular ⟨.polynomial 38,[388, 22, 38],⟨areaIndex (0,2,4),true,(39643/125000)⟩⟩,
   .regular ⟨.polynomial 18,[389, 4, 16],⟨areaIndex (0,2,8),true,(77453/250000)⟩⟩, .regular ⟨.polynomial 19,[390, 377, 25],⟨areaIndex (0,2,9),true,(350517/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 367, 356],⟨areaIndex (1,3,4),true,(165529/500000)⟩⟩, .regular ⟨.polynomial 47,[368, 21, 348],⟨areaIndex (1,4,9),true,(87699/250000)⟩⟩,
   .regular ⟨.polynomial 22,[43, 363, 26],⟨areaIndex (2,4,5),true,(119/320)⟩⟩, .regular ⟨.polynomial 23,[366, 12, 350],⟨areaIndex (2,4,9),true,(10799/31250)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(10799/31250)⟩, ⟨areaIndex (2,4,5),true,(119/320)⟩, ⟨areaIndex (1,4,9),true,(87699/250000)⟩,
   ⟨areaIndex (1,3,4),true,(165529/500000)⟩, ⟨areaIndex (0,2,9),true,(350517/1000000)⟩, ⟨areaIndex (0,2,8),true,(77453/250000)⟩,
   ⟨areaIndex (0,2,4),true,(39643/125000)⟩, ⟨areaIndex (0,1,4),true,(166757/500000)⟩, ⟨areaIndex (2,3,5),true,(364267/500000)⟩,
   ⟨areaIndex (1,3,5),true,(357243/500000)⟩, ⟨areaIndex (0,7,8),true,(19157/200000)⟩, ⟨areaIndex (1,5,8),false,(373079/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 24,[365, 22, 25],⟨areaIndex (2,5,8),true,(179351/500000)⟩⟩, .regular ⟨.polynomial 25,[366, 31, 45],⟨areaIndex (2,5,9),true,(418211/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[362, 28, 355],⟨areaIndex (3,4,7),true,(286657/1000000)⟩⟩, .regular ⟨.polynomial 48,[10, 385, 22, 42, 350],⟨areaIndex (0,4,7),true,(112813/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[403, 6, 11, 380, 351],⟨areaIndex (1,2,4),true,(19117/200000)⟩⟩, .regular ⟨.polynomial 39,[386, 362, 14, 373, 326],⟨areaIndex (1,3,9),true,(101867/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 32, 27, 364, 22],⟨areaIndex (2,3,8),true,(148073/1000000)⟩⟩, .regular ⟨.polynomial 50,[385, 34, 54, 372, 25],⟨areaIndex (1,5,7),true,(1728/15625)⟩⟩,
   .regular ⟨.polynomial 4,[16, 390, 365, 403, 376, 393, 345],⟨areaIndex (0,3,7),true,(5871/50000)⟩⟩, .regular ⟨.polynomial 30,[366, 14, 7, 398, 377, 57, 330],⟨areaIndex (0,8,9),true,(153703/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[364, 388, 8, 382, 10, 2, 42],⟨areaIndex (1,7,9),true,(77319/500000)⟩⟩, .regular ⟨.polynomial 40,[51, 378, 369, 17, 400, 12, 42],⟨areaIndex (0,5,8),true,(30383/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(30383/200000)⟩, ⟨areaIndex (1,7,9),true,(77319/500000)⟩, ⟨areaIndex (0,8,9),true,(153703/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(5871/50000)⟩, ⟨areaIndex (1,5,7),true,(1728/15625)⟩, ⟨areaIndex (2,3,8),true,(148073/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(101867/1000000)⟩, ⟨areaIndex (1,2,4),true,(19117/200000)⟩, ⟨areaIndex (0,4,7),true,(112813/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(286657/1000000)⟩, ⟨areaIndex (2,5,9),true,(418211/1000000)⟩, ⟨areaIndex (2,5,8),true,(179351/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 6,[15, 377, 9, 391, 384, 20, 44],⟨areaIndex (1,3,7),true,(23483/125000)⟩⟩, .regular ⟨.polynomial 42,[19, 371, 380, 53, 18, 375, 334],⟨areaIndex (0,4,8),true,(49439/500000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 41, 386, 22, 392, 376, 355],⟨areaIndex (2,4,7),true,(111579/1000000)⟩⟩, .regular ⟨.polynomial 8,[24, 397, 55, 4, 413, 30, 364],⟨areaIndex (5,7,9),true,(40319/250000)⟩⟩,
   .regular ⟨.polynomial 9,[35, 7, 3],⟨areaIndex (0,1,3),true,(216549/500000)⟩⟩, .regular ⟨.polynomial 34,[36, 13, 389],⟨areaIndex (0,1,4),true,(333627/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[37, 400, 7],⟨areaIndex (0,1,9),true,(93863/250000)⟩⟩, .regular ⟨.polynomial 44,[408, 7, 377],⟨areaIndex (0,3,5),true,(67583/200000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 10, 371],⟨areaIndex (0,4,9),true,(345581/1000000)⟩⟩, .regular ⟨.polynomial 36,[393, 13, 49],⟨areaIndex (1,4,5),true,(371023/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 11, 6],⟨areaIndex (1,5,9),true,(213253/500000)⟩⟩, .regular ⟨.polynomial 11,[16, 390, 383],⟨areaIndex (2,3,4),true,(334073/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(334073/1000000)⟩, ⟨areaIndex (1,5,9),true,(213253/500000)⟩, ⟨areaIndex (1,4,5),true,(371023/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(345581/1000000)⟩, ⟨areaIndex (0,3,5),true,(67583/200000)⟩, ⟨areaIndex (0,1,9),true,(93863/250000)⟩,
   ⟨areaIndex (0,1,4),true,(333627/1000000)⟩, ⟨areaIndex (0,1,3),true,(216549/500000)⟩, ⟨areaIndex (5,7,9),true,(40319/250000)⟩,
   ⟨areaIndex (2,4,7),true,(111579/1000000)⟩, ⟨areaIndex (0,4,8),true,(49439/500000)⟩, ⟨areaIndex (1,3,7),true,(23483/125000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 37,[345, 17, 382],⟨areaIndex (2,5,8),false,(665927/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 390, 53],⟨areaIndex (2,4,5),true,(37201/100000)⟩⟩,
   .regular ⟨.polynomial 14,[34],⟨areaIndex (3,4,5),false,(135733/500000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (2,4,5),false,(665927/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,4),false,(62799/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[377, 401, 25, 48, 33, 405, 29],⟨areaIndex (2,7,9),true,(164681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, true⟩,[377, 19, 412, 49, 12, 9],⟨areaIndex (0,4,7),true,(56471/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[378, 20, 413, 50, 419, 9, 385],⟨areaIndex (4,5,7),true,(167541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[377, 2, 414, 427, 12, 40, 389],⟨areaIndex (3,5,7),true,(17837/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[378, 3, 415, 428, 422, 26, 388],⟨areaIndex (3,7,8),true,(10073/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[379, 4, 416, 429, 22, 33, 384],⟨areaIndex (5,7,8),true,(144937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[378, 393, 23, 424, 16, 29, 12],⟨areaIndex (1,8,9),true,(82539/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(82539/500000)⟩, ⟨areaIndex (5,7,8),true,(144937/1000000)⟩, ⟨areaIndex (3,7,8),true,(10073/100000)⟩,
   ⟨areaIndex (3,5,7),true,(17837/50000)⟩, ⟨areaIndex (4,5,7),true,(167541/1000000)⟩, ⟨areaIndex (0,4,7),true,(56471/500000)⟩,
   ⟨areaIndex (2,7,9),true,(164681/1000000)⟩, ⟨areaIndex (2,3,4),false,(62799/100000)⟩, ⟨areaIndex (2,4,5),false,(665927/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(135733/500000)⟩, ⟨areaIndex (2,4,5),true,(37201/100000)⟩, ⟨areaIndex (2,5,8),false,(665927/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[377, 3, 28, 23, 377],⟨areaIndex (1,5,7),false,(445567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[377, 5, 29, 409, 51, 404, 36],⟨areaIndex (2,7,8),true,(969/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[49, 3, 58, 30, 419, 46, 31],⟨areaIndex (2,3,7),true,(192281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 399, 406, 32, 417, 26, 411],⟨areaIndex (1,7,8),true,(13381/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[361, 7, 405, 1, 439, 23, 438],⟨areaIndex (0,1,7),true,(1998/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[362, 8, 406, 2, 362],⟨areaIndex (2,3,7),false,(22863/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 10, 407, 27, 13, 15],⟨areaIndex (3,4,7),false,(480551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 11, 408, 28, 364, 405],⟨areaIndex (3,5,7),false,(307687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[19, 9, 6, 409, 412, 401, 399],⟨areaIndex (3,7,9),true,(126831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 398, 11, 405, 426, 40, 423],⟨areaIndex (1,2,8),true,(93541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 399, 12, 406, 414, 46, 16],⟨areaIndex (2,8,9),true,(159813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 12, 13, 405, 56, 34],⟨areaIndex (1,3,8),true,(2271/15625)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(2271/15625)⟩, ⟨areaIndex (2,8,9),true,(159813/1000000)⟩, ⟨areaIndex (1,2,8),true,(93541/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(126831/1000000)⟩, ⟨areaIndex (3,5,7),false,(307687/500000)⟩, ⟨areaIndex (3,4,7),false,(480551/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(22863/50000)⟩, ⟨areaIndex (0,1,7),true,(1998/15625)⟩, ⟨areaIndex (1,7,8),true,(13381/125000)⟩,
   ⟨areaIndex (2,3,7),true,(192281/1000000)⟩, ⟨areaIndex (2,7,8),true,(969/8000)⟩, ⟨areaIndex (1,5,7),false,(445567/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[4, 13, 14, 406, 389, 11],⟨areaIndex (1,5,8),false,(372893/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[385, 399, 404, 407, 40, 434, 431],⟨areaIndex (0,7,8),true,(95789/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 16],⟨areaIndex (1,3,5),true,(178657/250000)⟩⟩, .regular ⟨.polynomial 17,[13, 17],⟨areaIndex (2,3,5),true,(145741/200000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 21, 424],⟨areaIndex (0,1,4),true,(166907/500000)⟩⟩, .regular ⟨.polynomial 38,[448, 22, 38],⟨areaIndex (0,2,4),true,(317521/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[449, 4, 16],⟨areaIndex (0,2,8),true,(154957/500000)⟩⟩, .regular ⟨.polynomial 19,[450, 437, 25],⟨areaIndex (0,2,9),true,(350681/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 427, 416],⟨areaIndex (1,3,4),true,(20709/62500)⟩⟩, .regular ⟨.polynomial 47,[428, 21, 408],⟨areaIndex (1,4,9),true,(175539/500000)⟩⟩,
   .regular ⟨.polynomial 22,[43, 423, 26],⟨areaIndex (2,4,5),true,(9303/25000)⟩⟩, .regular ⟨.polynomial 23,[426, 12, 410],⟨areaIndex (2,4,9),true,(345813/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(345813/1000000)⟩, ⟨areaIndex (2,4,5),true,(9303/25000)⟩, ⟨areaIndex (1,4,9),true,(175539/500000)⟩,
   ⟨areaIndex (1,3,4),true,(20709/62500)⟩, ⟨areaIndex (0,2,9),true,(350681/1000000)⟩, ⟨areaIndex (0,2,8),true,(154957/500000)⟩,
   ⟨areaIndex (0,2,4),true,(317521/1000000)⟩, ⟨areaIndex (0,1,4),true,(166907/500000)⟩, ⟨areaIndex (2,3,5),true,(145741/200000)⟩,
   ⟨areaIndex (1,3,5),true,(178657/250000)⟩, ⟨areaIndex (0,7,8),true,(95789/1000000)⟩, ⟨areaIndex (1,5,8),false,(372893/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 24,[425, 22, 25],⟨areaIndex (2,5,8),true,(179531/500000)⟩⟩, .regular ⟨.polynomial 25,[426, 31, 45],⟨areaIndex (2,5,9),true,(418957/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[422, 28, 415],⟨areaIndex (3,4,7),true,(28673/100000)⟩⟩, .regular ⟨.polynomial 48,[10, 445, 22, 42, 410],⟨areaIndex (0,4,7),true,(112999/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[463, 6, 11, 440, 411],⟨areaIndex (1,2,4),true,(47833/500000)⟩⟩, .regular ⟨.polynomial 39,[446, 422, 14, 433, 386],⟨areaIndex (1,3,9),true,(50941/500000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 32, 27, 424, 22],⟨areaIndex (2,3,8),true,(7417/50000)⟩⟩, .regular ⟨.polynomial 50,[445, 34, 54, 432, 25],⟨areaIndex (1,5,7),true,(27691/250000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 450, 425, 463, 436, 453, 405],⟨areaIndex (0,3,7),true,(58719/500000)⟩⟩, .regular ⟨.polynomial 30,[426, 14, 7, 458, 437, 57, 390],⟨areaIndex (0,8,9),true,(76933/500000)⟩⟩,
   .regular ⟨.polynomial 31,[424, 448, 8, 442, 10, 2, 42],⟨areaIndex (1,7,9),true,(9687/62500)⟩⟩, .regular ⟨.polynomial 40,[51, 438, 429, 17, 460, 12, 42],⟨areaIndex (0,5,8),true,(38043/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(38043/250000)⟩, ⟨areaIndex (1,7,9),true,(9687/62500)⟩, ⟨areaIndex (0,8,9),true,(76933/500000)⟩,
   ⟨areaIndex (0,3,7),true,(58719/500000)⟩, ⟨areaIndex (1,5,7),true,(27691/250000)⟩, ⟨areaIndex (2,3,8),true,(7417/50000)⟩,
   ⟨areaIndex (1,3,9),true,(50941/500000)⟩, ⟨areaIndex (1,2,4),true,(47833/500000)⟩, ⟨areaIndex (0,4,7),true,(112999/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(28673/100000)⟩, ⟨areaIndex (2,5,9),true,(418957/1000000)⟩, ⟨areaIndex (2,5,8),true,(179531/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 6,[15, 437, 9, 451, 444, 20, 44],⟨areaIndex (1,3,7),true,(47021/250000)⟩⟩, .regular ⟨.polynomial 42,[19, 431, 440, 53, 18, 435, 394],⟨areaIndex (0,4,8),true,(49491/500000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 41, 446, 22, 452, 436, 415],⟨areaIndex (2,4,7),true,(111643/1000000)⟩⟩, .regular ⟨.polynomial 8,[24, 457, 55, 4, 473, 30, 424],⟨areaIndex (5,7,9),true,(3231/20000)⟩⟩,
   .regular ⟨.polynomial 9,[35, 7, 3],⟨areaIndex (0,1,3),true,(216697/500000)⟩⟩, .regular ⟨.polynomial 34,[36, 13, 449],⟨areaIndex (0,1,4),true,(333871/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[37, 460, 7],⟨areaIndex (0,1,9),true,(46983/125000)⟩⟩, .regular ⟨.polynomial 44,[468, 7, 437],⟨areaIndex (0,3,5),true,(84543/250000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 10, 431],⟨areaIndex (0,4,9),true,(43231/125000)⟩⟩, .regular ⟨.polynomial 36,[453, 13, 49],⟨areaIndex (1,4,5),true,(74261/200000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 11, 6],⟨areaIndex (1,5,9),true,(213653/500000)⟩⟩, .regular ⟨.polynomial 11,[16, 450, 443],⟨areaIndex (2,3,4),true,(16717/50000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(16717/50000)⟩, ⟨areaIndex (1,5,9),true,(213653/500000)⟩, ⟨areaIndex (1,4,5),true,(74261/200000)⟩,
   ⟨areaIndex (0,4,9),true,(43231/125000)⟩, ⟨areaIndex (0,3,5),true,(84543/250000)⟩, ⟨areaIndex (0,1,9),true,(46983/125000)⟩,
   ⟨areaIndex (0,1,4),true,(333871/1000000)⟩, ⟨areaIndex (0,1,3),true,(216697/500000)⟩, ⟨areaIndex (5,7,9),true,(3231/20000)⟩,
   ⟨areaIndex (2,4,7),true,(111643/1000000)⟩, ⟨areaIndex (0,4,8),true,(49491/500000)⟩, ⟨areaIndex (1,3,7),true,(47021/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 12,[9, 449, 52],⟨areaIndex (2,4,5),true,(46523/125000)⟩⟩, .regular ⟨.polynomial 14,[33],⟨areaIndex (3,4,5),false,(54259/200000)⟩⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (2,4,5),false,(33283/50000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (2,3,4),false,(78477/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[436, 460, 24, 47, 32, 464, 28],⟨areaIndex (2,7,9),true,(164759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, true⟩,[436, 18, 471, 48, 11, 8],⟨areaIndex (0,4,7),true,(56529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[437, 19, 472, 49, 478, 8, 444],⟨areaIndex (4,5,7),true,(41899/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[436, 2, 473, 486, 11, 39, 448],⟨areaIndex (3,5,7),true,(71367/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[437, 3, 474, 487, 481, 25, 447],⟨areaIndex (3,7,8),true,(100767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[438, 4, 475, 488, 21, 32, 443],⟨areaIndex (5,7,8),true,(72529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[437, 452, 22, 483, 15, 28, 11],⟨areaIndex (1,8,9),true,(82609/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[436, 3, 27, 22, 436],⟨areaIndex (1,5,7),false,(111313/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(111313/250000)⟩, ⟨areaIndex (1,8,9),true,(82609/500000)⟩, ⟨areaIndex (5,7,8),true,(72529/500000)⟩,
   ⟨areaIndex (3,7,8),true,(100767/1000000)⟩, ⟨areaIndex (3,5,7),true,(71367/200000)⟩, ⟨areaIndex (4,5,7),true,(41899/250000)⟩,
   ⟨areaIndex (0,4,7),true,(56529/500000)⟩, ⟨areaIndex (2,7,9),true,(164759/1000000)⟩, ⟨areaIndex (2,3,4),false,(78477/125000)⟩,
   ⟨areaIndex (2,4,5),false,(33283/50000)⟩, ⟨areaIndex (3,4,5),false,(54259/200000)⟩, ⟨areaIndex (2,4,5),true,(46523/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[436, 5, 28, 468, 50, 463, 35],⟨areaIndex (2,7,8),true,(12117/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[48, 3, 57, 29, 478, 45, 30],⟨areaIndex (2,3,7),true,(96233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[10, 458, 465, 31, 476, 25, 470],⟨areaIndex (1,7,8),true,(21417/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[420, 7, 464, 1, 498, 22, 497],⟨areaIndex (0,1,7),true,(63951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[421, 8, 465, 2, 421],⟨areaIndex (2,3,7),false,(91433/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 10, 466, 26, 13, 15],⟨areaIndex (3,4,7),false,(480309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 11, 467, 27, 423, 464],⟨areaIndex (3,5,7),false,(61517/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 456, 10, 463, 471, 43, 14],⟨areaIndex (2,8,9),true,(159933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[1, 10, 11, 462, 53, 31],⟨areaIndex (1,3,8),true,(36373/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[2, 11, 12, 463, 446, 9],⟨areaIndex (1,5,8),false,(372799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[442, 456, 461, 464, 37, 491, 488],⟨areaIndex (0,7,8),true,(95791/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 14],⟨areaIndex (2,3,5),true,(728787/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(728787/1000000)⟩, ⟨areaIndex (0,7,8),true,(95791/1000000)⟩, ⟨areaIndex (1,5,8),false,(372799/500000)⟩,
   ⟨areaIndex (1,3,8),true,(36373/250000)⟩, ⟨areaIndex (2,8,9),true,(159933/1000000)⟩, ⟨areaIndex (3,5,7),false,(61517/100000)⟩,
   ⟨areaIndex (3,4,7),false,(480309/1000000)⟩, ⟨areaIndex (2,3,7),false,(91433/200000)⟩, ⟨areaIndex (0,1,7),true,(63951/500000)⟩,
   ⟨areaIndex (1,7,8),true,(21417/200000)⟩, ⟨areaIndex (2,3,7),true,(96233/500000)⟩, ⟨areaIndex (2,7,8),true,(12117/100000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 46,[8, 18, 480],⟨areaIndex (0,1,4),true,(8349/25000)⟩⟩, .regular ⟨.polynomial 38,[504, 19, 34],⟨areaIndex (0,2,4),true,(317701/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[505, 3, 13],⟨areaIndex (0,2,8),true,(309961/1000000)⟩⟩, .regular ⟨.polynomial 19,[506, 493, 22],⟨areaIndex (0,2,9),true,(350759/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 483, 472],⟨areaIndex (1,3,4),true,(82873/250000)⟩⟩, .regular ⟨.polynomial 47,[484, 18, 464],⟨areaIndex (1,4,9),true,(175609/500000)⟩⟩,
   .regular ⟨.polynomial 22,[39, 479, 23],⟨areaIndex (2,4,5),true,(372239/1000000)⟩⟩, .regular ⟨.polynomial 23,[482, 11, 466],⟨areaIndex (2,4,9),true,(345933/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[481, 19, 22],⟨areaIndex (2,5,8),true,(89807/250000)⟩⟩, .regular ⟨.polynomial 25,[482, 28, 41],⟨areaIndex (2,5,9),true,(419309/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[478, 25, 471],⟨areaIndex (3,4,7),true,(286767/1000000)⟩⟩, .regular ⟨.polynomial 48,[10, 501, 19, 38, 466],⟨areaIndex (0,4,7),true,(56543/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(56543/500000)⟩, ⟨areaIndex (3,4,7),true,(286767/1000000)⟩, ⟨areaIndex (2,5,9),true,(419309/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(89807/250000)⟩, ⟨areaIndex (2,4,9),true,(345933/1000000)⟩, ⟨areaIndex (2,4,5),true,(372239/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(175609/500000)⟩, ⟨areaIndex (1,3,4),true,(82873/250000)⟩, ⟨areaIndex (0,2,9),true,(350759/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(309961/1000000)⟩, ⟨areaIndex (0,2,4),true,(317701/1000000)⟩, ⟨areaIndex (0,1,4),true,(8349/25000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 49,[519, 6, 11, 496, 467],⟨areaIndex (1,2,4),true,(47853/500000)⟩⟩, .regular ⟨.polynomial 28,[13, 28, 23, 479, 18],⟨areaIndex (2,3,8),true,(74237/500000)⟩⟩,
   .regular ⟨.polynomial 50,[500, 30, 49, 487, 21],⟨areaIndex (1,5,7),true,(110851/1000000)⟩⟩, .regular ⟨.polynomial 30,[480, 12, 5, 512, 491, 51, 444],⟨areaIndex (0,8,9),true,(153943/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[478, 502, 6, 496, 8, 1, 37],⟨areaIndex (1,7,9),true,(4849/31250)⟩⟩, .regular ⟨.polynomial 40,[45, 492, 483, 15, 514, 10, 37],⟨areaIndex (0,5,8),true,(19037/125000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 491, 7, 505, 498, 18, 39],⟨areaIndex (1,3,7),true,(188197/1000000)⟩⟩, .regular ⟨.polynomial 42,[17, 485, 494, 47, 16, 489, 448],⟨areaIndex (0,4,8),true,(12379/125000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 36, 500, 20, 506, 490, 469],⟨areaIndex (2,4,7),true,(4467/40000)⟩⟩, .regular ⟨.polynomial 34,[29, 9, 501],⟨areaIndex (0,1,4),true,(83497/250000)⟩⟩,
   .regular ⟨.polynomial 44,[519, 4, 488],⟨areaIndex (0,3,5),true,(42287/125000)⟩⟩, .regular ⟨.polynomial 35,[3, 7, 482],⟨areaIndex (0,4,9),true,(13839/40000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(13839/40000)⟩, ⟨areaIndex (0,3,5),true,(42287/125000)⟩, ⟨areaIndex (0,1,4),true,(83497/250000)⟩,
   ⟨areaIndex (2,4,7),true,(4467/40000)⟩, ⟨areaIndex (0,4,8),true,(12379/125000)⟩, ⟨areaIndex (1,3,7),true,(188197/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(19037/125000)⟩, ⟨areaIndex (1,7,9),true,(4849/31250)⟩, ⟨areaIndex (0,8,9),true,(153943/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(110851/1000000)⟩, ⟨areaIndex (2,3,8),true,(74237/500000)⟩, ⟨areaIndex (1,2,4),true,(47853/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 36,[504, 9, 41],⟨areaIndex (1,4,5),true,(371447/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 498, 42],⟨areaIndex (2,4,5),true,(372271/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[0],⟨areaIndex (2,3,4),false,(627729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[483, 507, 15, 35, 23, 511, 19],⟨areaIndex (2,7,9),true,(164797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, true⟩,[483, 11, 518, 36, 6, 4],⟨areaIndex (0,4,7),true,(56557/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,5, false⟩,[484, 12, 519, 37, 525, 4, 491],⟨areaIndex (4,5,7),true,(1341/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[483, 2, 520, 533, 7, 30, 495],⟨areaIndex (3,5,7),true,(4461/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[484, 3, 521, 534, 13, 22, 489],⟨areaIndex (5,7,8),true,(36279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[34, 0, 41, 17, 521, 32, 18],⟨areaIndex (2,3,7),true,(192561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 501, 508, 19, 519, 14, 513],⟨areaIndex (1,7,8),true,(107103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[463, 3, 507, 1, 463],⟨areaIndex (2,3,7),false,(2857/6250)⟩⟩, .regular ⟨.polynomial 38,[538, 6, 14],⟨areaIndex (0,2,4),true,(317789/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(317789/1000000)⟩, ⟨areaIndex (2,3,7),false,(2857/6250)⟩, ⟨areaIndex (1,7,8),true,(107103/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(192561/1000000)⟩, ⟨areaIndex (5,7,8),true,(36279/250000)⟩, ⟨areaIndex (3,5,7),true,(4461/12500)⟩,
   ⟨areaIndex (4,5,7),true,(1341/8000)⟩, ⟨areaIndex (0,4,7),true,(56557/500000)⟩, ⟨areaIndex (2,7,9),true,(164797/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(627729/1000000)⟩, ⟨areaIndex (2,4,5),true,(372271/1000000)⟩, ⟨areaIndex (1,4,5),true,(371447/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 22,[15, 509, 6],⟨areaIndex (2,4,5),true,(3723/10000)⟩⟩, .regular ⟨.polynomial 50,[523, 6, 18, 510, 2],⟨areaIndex (1,5,7),true,(55447/500000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 513, 504, 2, 535, 1, 11],⟨areaIndex (0,5,8),true,(76179/500000)⟩⟩, .regular ⟨.polynomial 44,[536, 0, 505],⟨areaIndex (0,3,5),true,(169179/500000)⟩⟩,
   .regular ⟨.polynomial 36,[520, 2, 10],⟨areaIndex (1,4,5),true,(371519/1000000)⟩⟩, .regular ⟨.polynomial 51,[3, 7, 9],⟨areaIndex (1,5,8),true,(363113/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(363113/1000000)⟩, ⟨areaIndex (1,4,5),true,(371519/1000000)⟩, ⟨areaIndex (0,3,5),true,(169179/500000)⟩,
   ⟨areaIndex (0,5,8),true,(76179/500000)⟩, ⟨areaIndex (1,5,7),true,(55447/500000)⟩, ⟨areaIndex (2,4,5),true,(3723/10000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(169179/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(371519/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(363113/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppppmStage1
