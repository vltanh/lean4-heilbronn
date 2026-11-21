module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((20387/100000),(116089/200000)), ((23363/200000),(286587/1000000)), ((116363/250000),(881577/1000000)), ((153423/250000),(907/1000)), ((23363/200000),(286587/1000000)), ((24937/40000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((195787/500000),(786863/1000000)), ((35783/250000),(95617/200000)), ((63687/125000),(907/1000)), ((252647/500000),(853423/1000000)), ((71/100),(1)), ((60803/500000),(556541/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(728578784617/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(850761759/1000000000)⟩, ⟨areaIndex (1,4,9),false,(176637/200000)⟩,
   ⟨areaIndex (1,3,9),false,(69364819989/100000000000)⟩, ⟨areaIndex (1,3,5),false,(197827241/200000000)⟩, ⟨areaIndex (1,3,4),false,(176637/200000)⟩,
   ⟨areaIndex (1,2,8),false,(326332740163/500000000000)⟩, ⟨areaIndex (1,2,4),false,(382381/500000)⟩, ⟨areaIndex (1,2,3),false,(346819567/500000000)⟩,
   ⟨areaIndex (0,3,5),false,(79613/100000)⟩, ⟨areaIndex (0,3,4),false,(74825664307/100000000000)⟩, ⟨areaIndex (0,2,9),false,(8895606803/15625000000)⟩,
   ⟨areaIndex (0,1,9),false,(3610329089/6250000000)⟩, ⟨areaIndex (0,1,4),false,(286587/1000000)⟩, ⟨areaIndex (0,1,3),false,(134806283557/200000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(23363/200000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(620635648729/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(713413/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(3758454947/12500000000)⟩,
   ⟨areaIndex (0,4,7),true,(17624401297/100000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(65193716443/200000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(52617479307/200000000000)⟩, ⟨areaIndex (0,2,3),true,(49327808693/125000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(23363/200000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (728578784617/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (850761759/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (176637/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (69364819989/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197827241/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (176637/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (326332740163/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (382381/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (346819567/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (79613/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (74825664307/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (8895606803/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (3610329089/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (286587/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (134806283557/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (23363/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (620635648729/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (713413/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (3758454947/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (17624401297/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (65193716443/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (52617479307/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (49327808693/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (23363/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 2 4 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 3 5 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 7 1 3 4 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 7 9 0 1 3 4

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,4,7,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def relation18 : Relation := .fan (0,1,9) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,3,4) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (1,2,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,3,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 7 1 3 4 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 8 0 2 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 3 7 0 1 4 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,2,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 31, 20],⟨areaIndex (1,4,8),false,(139437/200000)⟩⟩, .regular ⟨.polynomial 1,[52, 41, 50, 46, 14],⟨areaIndex (0,2,5),true,(115553/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[52, 32, 49, 36, 4],⟨areaIndex (0,1,3),true,(26227/100000)⟩⟩, .regular ⟨.polynomial 3,[0, 23, 44, 37, 13],⟨areaIndex (1,3,8),true,(60633/500000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 24, 45, 31, 14],⟨areaIndex (2,3,8),true,(135303/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 26, 45, 32, 15],⟨areaIndex (2,4,5),true,(23791/200000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 26, 49, 30, 7],⟨areaIndex (0,4,8),true,(135657/1000000)⟩⟩, .regular ⟨.polynomial 7,[32, 3, 30, 41, 31, 39, 15],⟨areaIndex (4,7,8),true,(149317/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 32, 26, 53, 49, 2, 9],⟨areaIndex (0,5,8),true,(66629/500000)⟩⟩, .regular ⟨.polynomial 9,[43, 32, 29, 45, 5, 34, 8],⟨areaIndex (2,3,7),true,(61873/500000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 47, 53, 38, 60, 27, 24],⟨areaIndex (4,7,9),true,(159527/1000000)⟩⟩, .regular ⟨.polynomial 11,[52, 2, 29],⟨areaIndex (0,3,5),true,(159629/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(159629/500000)⟩, ⟨areaIndex (4,7,9),true,(159527/1000000)⟩, ⟨areaIndex (2,3,7),true,(61873/500000)⟩,
   ⟨areaIndex (0,5,8),true,(66629/500000)⟩, ⟨areaIndex (4,7,8),true,(149317/1000000)⟩, ⟨areaIndex (0,4,8),true,(135657/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(23791/200000)⟩, ⟨areaIndex (2,3,8),true,(135303/1000000)⟩, ⟨areaIndex (1,3,8),true,(60633/500000)⟩,
   ⟨areaIndex (0,1,3),true,(26227/100000)⟩, ⟨areaIndex (0,2,5),true,(115553/1000000)⟩, ⟨areaIndex (1,4,8),false,(139437/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48, 44, 2],⟨areaIndex (1,2,3),true,(154873/500000)⟩⟩, .regular ⟨.polynomial 13,[38, 36, 5],⟨areaIndex (2,4,8),true,(335317/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (1,2,5),true,(154873/500000)⟩⟩, .regular ⟨.polynomial 15,[36],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[28, 44, 53, 64, 59, 50, 35],⟨areaIndex (3,4,7),true,(713/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[28, 39, 54, 61, 58, 12, 33],⟨areaIndex (3,7,8),true,(9991/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[28, 38, 11, 59, 68, 23],⟨areaIndex (1,4,8),false,(324563/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[29, 39, 12, 60, 64, 20],⟨areaIndex (2,4,8),false,(606583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[21, 3, 45, 10, 5, 53, 49],⟨areaIndex (1,5,7),true,(126367/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[22, 41, 7, 16, 66, 64],⟨areaIndex (0,4,8),true,(31447/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[23, 42, 8, 17, 20, 10, 62],⟨areaIndex (0,5,8),true,(92321/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[3, 15, 46, 48, 50, 18],⟨areaIndex (2,3,7),true,(63573/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(63573/500000)⟩, ⟨areaIndex (0,5,8),true,(92321/500000)⟩, ⟨areaIndex (0,4,8),true,(31447/200000)⟩,
   ⟨areaIndex (1,5,7),true,(126367/500000)⟩, ⟨areaIndex (2,4,8),false,(606583/1000000)⟩, ⟨areaIndex (1,4,8),false,(324563/500000)⟩,
   ⟨areaIndex (3,7,8),true,(9991/100000)⟩, ⟨areaIndex (3,4,7),true,(713/2000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(154873/500000)⟩, ⟨areaIndex (2,4,8),true,(335317/1000000)⟩, ⟨areaIndex (1,2,3),true,(154873/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[4, 16, 47, 49, 50, 43, 40],⟨areaIndex (3,7,9),true,(121517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[25, 14, 47, 50, 76, 75, 72],⟨areaIndex (0,1,7),true,(119781/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 8],⟨areaIndex (2,3,4),true,(8747/12500)⟩⟩, .regular ⟨.polynomial 17,[50, 9],⟨areaIndex (2,3,5),true,(8747/12500)⟩⟩,
   .regular ⟨.polynomial 18,[2, 65, 56],⟨areaIndex (0,1,9),true,(305781/1000000)⟩⟩, .regular ⟨.polynomial 19,[70, 7, 49],⟨areaIndex (0,3,4),true,(68647/200000)⟩⟩,
   .regular ⟨.polynomial 20,[71, 7, 48],⟨areaIndex (0,3,5),true,(185321/500000)⟩⟩, .regular ⟨.polynomial 21,[67, 63, 7],⟨areaIndex (1,2,3),true,(156573/500000)⟩⟩,
   .regular ⟨.polynomial 22,[64, 60, 7],⟨areaIndex (1,3,9),true,(307517/1000000)⟩⟩, .regular ⟨.polynomial 2,[83, 0, 4, 67, 35],⟨areaIndex (0,1,3),true,(11507/40000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 28, 19, 7, 18],⟨areaIndex (1,2,4),true,(140021/500000)⟩⟩, .regular ⟨.polynomial 3,[1, 55, 76, 69, 45],⟨areaIndex (1,3,8),true,(15553/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(15553/125000)⟩, ⟨areaIndex (1,2,4),true,(140021/500000)⟩, ⟨areaIndex (0,1,3),true,(11507/40000)⟩,
   ⟨areaIndex (1,3,9),true,(307517/1000000)⟩, ⟨areaIndex (1,2,3),true,(156573/500000)⟩, ⟨areaIndex (0,3,5),true,(185321/500000)⟩,
   ⟨areaIndex (0,3,4),true,(68647/200000)⟩, ⟨areaIndex (0,1,9),true,(305781/1000000)⟩, ⟨areaIndex (2,3,5),true,(8747/12500)⟩,
   ⟨areaIndex (2,3,4),true,(8747/12500)⟩, ⟨areaIndex (0,1,7),true,(119781/1000000)⟩, ⟨areaIndex (3,7,9),true,(121517/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 4,[82, 56, 77, 9, 46],⟨areaIndex (2,3,8),true,(136019/1000000)⟩⟩, .regular ⟨.polynomial 24,[2, 58, 66, 10, 42],⟨areaIndex (2,4,5),true,(61021/500000)⟩⟩,
   .regular ⟨.polynomial 25,[87, 10, 7, 23, 42],⟨areaIndex (0,2,5),true,(90929/500000)⟩⟩, .regular ⟨.polynomial 26,[73, 76, 58, 13, 6, 78, 41],⟨areaIndex (0,3,7),true,(21791/125000)⟩⟩,
   .regular ⟨.polynomial 7,[65, 4, 63, 74, 26, 72, 48],⟨areaIndex (4,7,8),true,(157291/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 27, 59, 86, 82, 3, 42],⟨areaIndex (0,5,8),true,(188183/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[76, 65, 62, 78, 6, 67, 23],⟨areaIndex (2,3,7),true,(1667/12500)⟩⟩, .regular ⟨.polynomial 27,[89, 58, 12, 29, 4, 63, 27],⟨areaIndex (0,4,8),true,(39227/200000)⟩⟩,
   .regular ⟨.polynomial 10,[78, 81, 14, 72, 94, 19, 58],⟨areaIndex (4,7,9),true,(166851/1000000)⟩⟩, .regular ⟨.polynomial 28,[89, 5, 2],⟨areaIndex (0,2,3),true,(25043/62500)⟩⟩,
   .regular ⟨.polynomial 29,[87, 2, 66],⟨areaIndex (0,3,4),true,(76427/200000)⟩⟩, .regular ⟨.polynomial 11,[88, 5, 65],⟨areaIndex (0,3,5),true,(374183/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(374183/1000000)⟩, ⟨areaIndex (0,3,4),true,(76427/200000)⟩, ⟨areaIndex (0,2,3),true,(25043/62500)⟩,
   ⟨areaIndex (4,7,9),true,(166851/1000000)⟩, ⟨areaIndex (0,4,8),true,(39227/200000)⟩, ⟨areaIndex (2,3,7),true,(1667/12500)⟩,
   ⟨areaIndex (0,5,8),true,(188183/1000000)⟩, ⟨areaIndex (4,7,8),true,(157291/1000000)⟩, ⟨areaIndex (0,3,7),true,(21791/125000)⟩,
   ⟨areaIndex (0,2,5),true,(90929/500000)⟩, ⟨areaIndex (2,4,5),true,(61021/500000)⟩, ⟨areaIndex (2,3,8),true,(136019/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 12,[84, 80, 5],⟨areaIndex (1,2,3),true,(998/3125)⟩⟩, .regular ⟨.polynomial 13,[74, 72, 8],⟨areaIndex (2,4,8),true,(343291/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (1,2,5),true,(998/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[63, 79, 88, 25, 4, 85, 70],⟨areaIndex (3,4,7),true,(365543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[63, 74, 89, 96, 93, 15, 68],⟨areaIndex (3,7,8),true,(100027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[63, 73, 9, 94, 7, 26],⟨areaIndex (2,3,8),true,(136773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[63, 72, 12, 95, 28, 86, 33],⟨areaIndex (1,7,8),true,(114787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[61, 78, 0, 91, 22, 81, 71],⟨areaIndex (3,7,9),true,(123567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[59, 0, 84, 88, 106, 9, 94],⟨areaIndex (0,4,7),true,(88519/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[58, 5, 82, 14, 6, 90, 86],⟨areaIndex (1,5,7),true,(64729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[59, 78, 8, 4, 19, 10, 98],⟨areaIndex (0,5,8),true,(216173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[60, 79, 9, 5, 67, 66],⟨areaIndex (1,2,8),false,(130493/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(130493/200000)⟩, ⟨areaIndex (0,5,8),true,(216173/1000000)⟩, ⟨areaIndex (1,5,7),true,(64729/250000)⟩,
   ⟨areaIndex (0,4,7),true,(88519/500000)⟩, ⟨areaIndex (3,7,9),true,(123567/1000000)⟩, ⟨areaIndex (1,7,8),true,(114787/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(136773/1000000)⟩, ⟨areaIndex (3,7,8),true,(100027/1000000)⟩, ⟨areaIndex (3,4,7),true,(365543/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(998/3125)⟩, ⟨areaIndex (2,4,8),true,(343291/1000000)⟩, ⟨areaIndex (1,2,3),true,(998/3125)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[60, 15, 82, 85, 111, 110, 31],⟨areaIndex (0,1,7),true,(77/625)⟩⟩, .regular ⟨.polynomial 16,[84, 8],⟨areaIndex (2,3,4),true,(699877/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[85, 9],⟨areaIndex (2,3,5),true,(699877/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 100, 91],⟨areaIndex (0,1,9),true,(773/2500)⟩⟩,
   .regular ⟨.polynomial 20,[105, 5, 82],⟨areaIndex (0,3,5),true,(402173/1000000)⟩⟩, .regular ⟨.polynomial 22,[97, 93, 9],⟨areaIndex (1,3,9),true,(309567/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[116, 0, 2, 100, 68],⟨areaIndex (0,1,3),true,(72677/250000)⟩⟩, .regular ⟨.polynomial 3,[0, 87, 108, 101, 77],⟨areaIndex (1,3,8),true,(124801/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[22, 88, 109, 6, 78],⟨areaIndex (2,3,8),true,(34197/250000)⟩⟩, .regular ⟨.polynomial 25,[118, 6, 4, 18, 73],⟨areaIndex (0,2,5),true,(48913/250000)⟩⟩,
   .regular ⟨.polynomial 26,[104, 107, 89, 9, 4, 13, 72],⟨areaIndex (0,3,7),true,(35219/200000)⟩⟩, .regular ⟨.polynomial 7,[96, 3, 94, 105, 21, 103, 79],⟨areaIndex (4,7,8),true,(15841/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(15841/100000)⟩, ⟨areaIndex (0,3,7),true,(35219/200000)⟩, ⟨areaIndex (0,2,5),true,(48913/250000)⟩,
   ⟨areaIndex (2,3,8),true,(34197/250000)⟩, ⟨areaIndex (1,3,8),true,(124801/1000000)⟩, ⟨areaIndex (0,1,3),true,(72677/250000)⟩,
   ⟨areaIndex (1,3,9),true,(309567/1000000)⟩, ⟨areaIndex (0,3,5),true,(402173/1000000)⟩, ⟨areaIndex (0,1,9),true,(773/2500)⟩,
   ⟨areaIndex (2,3,5),true,(699877/1000000)⟩, ⟨areaIndex (2,3,4),true,(699877/1000000)⟩, ⟨areaIndex (0,1,7),true,(77/625)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 9,[106, 95, 92, 108, 4, 97, 53],⟨areaIndex (2,3,7),true,(66707/500000)⟩⟩, .regular ⟨.polynomial 27,[27, 88, 8, 23, 3, 93, 57],⟨areaIndex (0,4,8),true,(53341/250000)⟩⟩,
   .regular ⟨.polynomial 10,[108, 111, 27, 102, 124, 18, 88],⟨areaIndex (4,7,9),true,(86287/500000)⟩⟩, .regular ⟨.polynomial 28,[119, 4, 2],⟨areaIndex (0,2,3),true,(402509/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[117, 2, 96],⟨areaIndex (0,3,4),true,(99841/250000)⟩⟩, .regular ⟨.polynomial 12,[113, 109, 4],⟨areaIndex (1,2,3),true,(159707/500000)⟩⟩,
   .regular ⟨.polynomial 13,[103, 101, 6],⟨areaIndex (2,4,8),true,(34441/100000)⟩⟩, .regular ⟨.polynomial 14,[1],⟨areaIndex (1,2,5),true,(159707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[92, 108, 117, 19, 3, 114, 99],⟨areaIndex (3,4,7),true,(368317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[92, 103, 118, 125, 122, 12, 97],⟨areaIndex (3,7,8),true,(12519/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[92, 102, 8, 123, 6, 20],⟨areaIndex (2,3,8),true,(68507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[92, 101, 24, 124, 22, 115, 25],⟨areaIndex (1,7,8),true,(115909/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(115909/1000000)⟩, ⟨areaIndex (2,3,8),true,(68507/500000)⟩, ⟨areaIndex (3,7,8),true,(12519/125000)⟩,
   ⟨areaIndex (3,4,7),true,(368317/1000000)⟩, ⟨areaIndex (1,2,5),true,(159707/500000)⟩, ⟨areaIndex (2,4,8),true,(34441/100000)⟩,
   ⟨areaIndex (1,2,3),true,(159707/500000)⟩, ⟨areaIndex (0,3,4),true,(99841/250000)⟩, ⟨areaIndex (0,2,3),true,(402509/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(86287/500000)⟩, ⟨areaIndex (0,4,8),true,(53341/250000)⟩, ⟨areaIndex (2,3,7),true,(66707/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[24, 107, 0, 120, 18, 110, 100],⟨areaIndex (3,7,9),true,(30967/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[86, 4, 110, 12, 5, 118, 114],⟨areaIndex (1,5,7),true,(259599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[87, 106, 7, 3, 16, 21, 126],⟨areaIndex (0,5,8),true,(114691/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[88, 107, 8, 4, 95, 94],⟨areaIndex (1,2,8),false,(652371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[88, 13, 110, 113, 139, 138, 24],⟨areaIndex (0,1,7),true,(30909/250000)⟩⟩, .regular ⟨.polynomial 16,[112, 7],⟨areaIndex (2,3,4),true,(350001/500000)⟩⟩,
   .regular ⟨.polynomial 17,[113, 8],⟨areaIndex (2,3,5),true,(350001/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 128, 119],⟨areaIndex (0,1,9),true,(77409/250000)⟩⟩,
   .regular ⟨.polynomial 20,[133, 5, 110],⟨areaIndex (0,3,5),true,(207691/500000)⟩⟩, .regular ⟨.polynomial 22,[125, 121, 8],⟨areaIndex (1,3,9),true,(77467/250000)⟩⟩,
   .regular ⟨.polynomial 2,[144, 0, 2, 128, 96],⟨areaIndex (0,1,3),true,(2911/10000)⟩⟩, .regular ⟨.polynomial 3,[0, 115, 136, 129, 105],⟨areaIndex (1,3,8),true,(124849/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(124849/1000000)⟩, ⟨areaIndex (0,1,3),true,(2911/10000)⟩, ⟨areaIndex (1,3,9),true,(77467/250000)⟩,
   ⟨areaIndex (0,3,5),true,(207691/500000)⟩, ⟨areaIndex (0,1,9),true,(77409/250000)⟩, ⟨areaIndex (2,3,5),true,(350001/500000)⟩,
   ⟨areaIndex (2,3,4),true,(350001/500000)⟩, ⟨areaIndex (0,1,7),true,(30909/250000)⟩, ⟨areaIndex (1,2,8),false,(652371/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(114691/500000)⟩, ⟨areaIndex (1,5,7),true,(259599/1000000)⟩, ⟨areaIndex (3,7,9),true,(30967/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 4,[20, 116, 137, 6, 106],⟨areaIndex (2,3,8),true,(137029/1000000)⟩⟩, .regular ⟨.polynomial 25,[146, 6, 4, 17, 101],⟨areaIndex (0,2,5),true,(199951/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[123, 2, 121, 132, 19, 130, 106],⟨areaIndex (4,7,8),true,(158567/1000000)⟩⟩, .regular ⟨.polynomial 9,[133, 122, 119, 135, 3, 124, 80],⟨areaIndex (2,3,7),true,(133421/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[150, 15, 138, 132, 8, 19, 102],⟨areaIndex (0,3,7),true,(177173/1000000)⟩⟩, .regular ⟨.polynomial 27,[25, 116, 8, 22, 3, 121, 85],⟨areaIndex (0,4,8),true,(13719/62500)⟩⟩,
   .regular ⟨.polynomial 10,[136, 139, 25, 130, 152, 17, 116],⟨areaIndex (4,7,9),true,(175003/1000000)⟩⟩, .regular ⟨.polynomial 28,[147, 2, 3],⟨areaIndex (0,2,3),true,(201797/500000)⟩⟩,
   .regular ⟨.polynomial 29,[145, 2, 124],⟨areaIndex (0,3,4),true,(6336/15625)⟩⟩, .regular ⟨.polynomial 12,[141, 137, 5],⟨areaIndex (1,2,3),true,(319421/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[131, 129, 7],⟨areaIndex (2,4,8),true,(344567/1000000)⟩⟩, .regular ⟨.polynomial 14,[1],⟨areaIndex (1,2,5),true,(319421/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(319421/1000000)⟩, ⟨areaIndex (2,4,8),true,(344567/1000000)⟩, ⟨areaIndex (1,2,3),true,(319421/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(6336/15625)⟩, ⟨areaIndex (0,2,3),true,(201797/500000)⟩, ⟨areaIndex (4,7,9),true,(175003/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(13719/62500)⟩, ⟨areaIndex (0,3,7),true,(177173/1000000)⟩, ⟨areaIndex (2,3,7),true,(133421/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(158567/1000000)⟩, ⟨areaIndex (0,2,5),true,(199951/1000000)⟩, ⟨areaIndex (2,3,8),true,(137029/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[120, 136, 145, 19, 3, 142, 127],⟨areaIndex (3,4,7),true,(73861/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[120, 131, 146, 153, 150, 12, 125],⟨areaIndex (3,7,8),true,(3131/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[120, 130, 8, 151, 6, 20],⟨areaIndex (2,3,8),true,(34291/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[120, 129, 24, 152, 22, 143, 25],⟨areaIndex (1,7,8),true,(2901/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[24, 135, 0, 148, 18, 138, 128],⟨areaIndex (3,7,9),true,(30979/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[114, 4, 138, 13, 5, 146, 142],⟨areaIndex (1,5,7),true,(129919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[115, 134, 7, 3, 16, 21, 154],⟨areaIndex (0,5,8),true,(235259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[116, 135, 8, 4, 123, 122],⟨areaIndex (1,2,8),false,(326179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[116, 13, 138, 141, 167, 166, 24],⟨areaIndex (0,1,7),true,(30923/250000)⟩⟩, .regular ⟨.polynomial 16,[140, 7],⟨areaIndex (2,3,4),true,(350021/500000)⟩⟩,
   .regular ⟨.polynomial 17,[141, 8],⟨areaIndex (2,3,5),true,(350021/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 156, 147],⟨areaIndex (0,1,9),true,(77423/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(77423/250000)⟩, ⟨areaIndex (2,3,5),true,(350021/500000)⟩, ⟨areaIndex (2,3,4),true,(350021/500000)⟩,
   ⟨areaIndex (0,1,7),true,(30923/250000)⟩, ⟨areaIndex (1,2,8),false,(326179/500000)⟩, ⟨areaIndex (0,5,8),true,(235259/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(129919/500000)⟩, ⟨areaIndex (3,7,9),true,(30979/250000)⟩, ⟨areaIndex (1,7,8),true,(2901/25000)⟩,
   ⟨areaIndex (2,3,8),true,(34291/250000)⟩, ⟨areaIndex (3,7,8),true,(3131/31250)⟩, ⟨areaIndex (3,4,7),true,(73861/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 20,[161, 5, 138],⟨areaIndex (0,3,5),true,(421259/1000000)⟩⟩, .regular ⟨.polynomial 22,[153, 149, 8],⟨areaIndex (1,3,9),true,(77479/250000)⟩⟩,
   .regular ⟨.polynomial 2,[172, 0, 2, 156, 124],⟨areaIndex (0,1,3),true,(18197/62500)⟩⟩, .regular ⟨.polynomial 3,[0, 143, 164, 157, 133],⟨areaIndex (1,3,8),true,(15607/125000)⟩⟩,
   .regular ⟨.polynomial 4,[20, 144, 165, 6, 134],⟨areaIndex (2,3,8),true,(137169/1000000)⟩⟩, .regular ⟨.polynomial 25,[174, 6, 4, 17, 129],⟨areaIndex (0,2,5),true,(40371/200000)⟩⟩,
   .regular ⟨.polynomial 7,[151, 2, 149, 160, 19, 158, 134],⟨areaIndex (4,7,8),true,(158589/1000000)⟩⟩, .regular ⟨.polynomial 9,[161, 150, 147, 163, 3, 152, 108],⟨areaIndex (2,3,7),true,(66711/500000)⟩⟩,
   .regular ⟨.polynomial 30,[178, 15, 166, 160, 8, 19, 130],⟨areaIndex (0,3,7),true,(177549/1000000)⟩⟩, .regular ⟨.polynomial 27,[25, 144, 8, 22, 3, 149, 113],⟨areaIndex (0,4,8),true,(44423/200000)⟩⟩,
   .regular ⟨.polynomial 10,[164, 167, 25, 158, 180, 17, 144],⟨areaIndex (4,7,9),true,(175859/1000000)⟩⟩, .regular ⟨.polynomial 28,[175, 2, 3],⟨areaIndex (0,2,3),true,(403971/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(403971/1000000)⟩, ⟨areaIndex (4,7,9),true,(175859/1000000)⟩, ⟨areaIndex (0,4,8),true,(44423/200000)⟩,
   ⟨areaIndex (0,3,7),true,(177549/1000000)⟩, ⟨areaIndex (2,3,7),true,(66711/500000)⟩, ⟨areaIndex (4,7,8),true,(158589/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(40371/200000)⟩, ⟨areaIndex (2,3,8),true,(137169/1000000)⟩, ⟨areaIndex (1,3,8),true,(15607/125000)⟩,
   ⟨areaIndex (0,1,3),true,(18197/62500)⟩, ⟨areaIndex (1,3,9),true,(77479/250000)⟩, ⟨areaIndex (0,3,5),true,(421259/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 29,[173, 2, 152],⟨areaIndex (0,3,4),true,(81623/200000)⟩⟩, .regular ⟨.polynomial 12,[169, 165, 5],⟨areaIndex (1,2,3),true,(159711/500000)⟩⟩,
   .regular ⟨.polynomial 13,[159, 157, 7],⟨areaIndex (2,4,8),true,(344589/1000000)⟩⟩, .regular ⟨.polynomial 14,[1],⟨areaIndex (1,2,5),true,(159711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[148, 164, 173, 19, 3, 170, 155],⟨areaIndex (3,4,7),true,(14789/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[148, 159, 174, 181, 178, 12, 153],⟨areaIndex (3,7,8),true,(20043/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[148, 158, 8, 179, 6, 20],⟨areaIndex (2,3,8),true,(2144/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[148, 157, 24, 180, 22, 171, 25],⟨areaIndex (1,7,8),true,(58037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[24, 163, 0, 176, 18, 166, 156],⟨areaIndex (3,7,9),true,(123923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[142, 4, 166, 13, 5, 174, 170],⟨areaIndex (1,5,7),true,(129969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[143, 162, 7, 3, 16, 21, 182],⟨areaIndex (0,5,8),true,(7433/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[144, 163, 8, 4, 151, 150],⟨areaIndex (1,2,8),false,(163089/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(163089/250000)⟩, ⟨areaIndex (0,5,8),true,(7433/31250)⟩, ⟨areaIndex (1,5,7),true,(129969/500000)⟩,
   ⟨areaIndex (3,7,9),true,(123923/1000000)⟩, ⟨areaIndex (1,7,8),true,(58037/500000)⟩, ⟨areaIndex (2,3,8),true,(2144/15625)⟩,
   ⟨areaIndex (3,7,8),true,(20043/200000)⟩, ⟨areaIndex (3,4,7),true,(14789/40000)⟩, ⟨areaIndex (1,2,5),true,(159711/500000)⟩,
   ⟨areaIndex (2,4,8),true,(344589/1000000)⟩, ⟨areaIndex (1,2,3),true,(159711/500000)⟩, ⟨areaIndex (0,3,4),true,(81623/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[144, 13, 166, 169, 195, 194, 24],⟨areaIndex (0,1,7),true,(123699/1000000)⟩⟩, .regular ⟨.polynomial 16,[168, 7],⟨areaIndex (2,3,4),true,(140013/200000)⟩⟩,
   .regular ⟨.polynomial 17,[169, 8],⟨areaIndex (2,3,5),true,(140013/200000)⟩⟩, .regular ⟨.polynomial 18,[2, 184, 175],⟨areaIndex (0,1,9),true,(309699/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[189, 5, 166],⟨areaIndex (0,3,5),true,(26491/62500)⟩⟩, .regular ⟨.polynomial 22,[181, 177, 8],⟨areaIndex (1,3,9),true,(309923/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[200, 0, 2, 184, 152],⟨areaIndex (0,1,3),true,(145579/500000)⟩⟩, .regular ⟨.polynomial 3,[0, 171, 192, 185, 161],⟨areaIndex (1,3,8),true,(124857/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[20, 172, 193, 6, 162],⟨areaIndex (2,3,8),true,(137219/1000000)⟩⟩, .regular ⟨.polynomial 25,[202, 6, 4, 17, 157],⟨areaIndex (0,2,5),true,(202697/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[179, 2, 177, 188, 19, 186, 162],⟨areaIndex (4,7,8),true,(2478/15625)⟩⟩, .regular ⟨.polynomial 30,[205, 14, 193, 187, 7, 18, 157],⟨areaIndex (0,3,7),true,(1777/10000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(1777/10000)⟩, ⟨areaIndex (4,7,8),true,(2478/15625)⟩, ⟨areaIndex (0,2,5),true,(202697/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(137219/1000000)⟩, ⟨areaIndex (1,3,8),true,(124857/1000000)⟩, ⟨areaIndex (0,1,3),true,(145579/500000)⟩,
   ⟨areaIndex (1,3,9),true,(309923/1000000)⟩, ⟨areaIndex (0,3,5),true,(26491/62500)⟩, ⟨areaIndex (0,1,9),true,(309699/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(140013/200000)⟩, ⟨areaIndex (2,3,4),true,(140013/200000)⟩, ⟨areaIndex (0,1,7),true,(123699/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[24, 171, 7, 21, 2, 176, 140],⟨areaIndex (0,4,8),true,(223237/1000000)⟩⟩, .regular ⟨.polynomial 10,[191, 194, 24, 185, 207, 16, 171],⟨areaIndex (4,7,9),true,(8811/50000)⟩⟩,
   .regular ⟨.polynomial 28,[202, 2, 30],⟨areaIndex (0,2,3),true,(202061/500000)⟩⟩, .regular ⟨.polynomial 29,[200, 2, 179],⟨areaIndex (0,3,4),true,(409237/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[185, 183, 5],⟨areaIndex (2,4,8),true,(21537/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[173, 189, 198, 16, 1, 195, 180],⟨areaIndex (3,4,7),true,(184953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[173, 184, 199, 206, 203, 9, 178],⟨areaIndex (3,7,8),true,(100223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[173, 183, 6, 204, 4, 17],⟨areaIndex (2,3,8),true,(68619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[173, 182, 21, 205, 19, 196, 22],⟨areaIndex (1,7,8),true,(58043/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[21, 188, 0, 201, 15, 191, 181],⟨areaIndex (3,7,9),true,(30981/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[167, 186, 5, 2, 12, 17, 206],⟨areaIndex (0,5,8),true,(239001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[167, 9, 189, 192, 218, 217, 19],⟨areaIndex (0,1,7),true,(1237/10000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(1237/10000)⟩, ⟨areaIndex (0,5,8),true,(239001/1000000)⟩, ⟨areaIndex (3,7,9),true,(30981/250000)⟩,
   ⟨areaIndex (1,7,8),true,(58043/500000)⟩, ⟨areaIndex (2,3,8),true,(68619/500000)⟩, ⟨areaIndex (3,7,8),true,(100223/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(184953/500000)⟩, ⟨areaIndex (2,4,8),true,(21537/62500)⟩, ⟨areaIndex (0,3,4),true,(409237/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(202061/500000)⟩, ⟨areaIndex (4,7,9),true,(8811/50000)⟩, ⟨areaIndex (0,4,8),true,(223237/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 16,[191, 5],⟨areaIndex (2,3,4),true,(700073/1000000)⟩⟩, .regular ⟨.polynomial 17,[192, 6],⟨areaIndex (2,3,5),true,(700073/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 207, 198],⟨areaIndex (0,1,9),true,(3097/10000)⟩⟩, .regular ⟨.polynomial 20,[212, 4, 189],⟨areaIndex (0,3,5),true,(425001/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[204, 200, 6],⟨areaIndex (1,3,9),true,(77481/250000)⟩⟩, .regular ⟨.polynomial 4,[14, 193, 214, 4, 183],⟨areaIndex (2,3,8),true,(137239/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[223, 4, 2, 38, 178],⟨areaIndex (0,2,5),true,(203067/1000000)⟩⟩, .regular ⟨.polynomial 30,[225, 9, 213, 207, 4, 13, 177],⟨areaIndex (0,3,7),true,(44441/250000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 191, 4, 15, 1, 196, 160],⟨areaIndex (0,4,8),true,(223727/1000000)⟩⟩, .regular ⟨.polynomial 28,[221, 1, 49],⟨areaIndex (0,2,3),true,(202093/500000)⟩⟩,
   .regular ⟨.polynomial 29,[219, 1, 198],⟨areaIndex (0,3,4),true,(409727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[191, 207, 216, 11, 0, 213, 198],⟨areaIndex (3,4,7),true,(73997/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(73997/200000)⟩, ⟨areaIndex (0,3,4),true,(409727/1000000)⟩, ⟨areaIndex (0,2,3),true,(202093/500000)⟩,
   ⟨areaIndex (0,4,8),true,(223727/1000000)⟩, ⟨areaIndex (0,3,7),true,(44441/250000)⟩, ⟨areaIndex (0,2,5),true,(203067/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(137239/1000000)⟩, ⟨areaIndex (1,3,9),true,(77481/250000)⟩, ⟨areaIndex (0,3,5),true,(425001/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(3097/10000)⟩, ⟨areaIndex (2,3,5),true,(700073/1000000)⟩, ⟨areaIndex (2,3,4),true,(700073/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[191, 202, 217, 224, 221, 6, 196],⟨areaIndex (3,7,8),true,(50113/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[191, 201, 4, 222, 3, 12],⟨areaIndex (2,3,8),true,(137247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[183, 202, 21, 0, 7, 10, 222],⟨areaIndex (0,5,8),true,(47901/200000)⟩⟩, .regular ⟨.polynomial 16,[206, 2],⟨areaIndex (2,3,4),true,(175019/250000)⟩⟩,
   .regular ⟨.polynomial 17,[207, 3],⟨areaIndex (2,3,5),true,(175019/250000)⟩⟩, .regular ⟨.polynomial 20,[226, 2, 203],⟨areaIndex (0,3,5),true,(85101/200000)⟩⟩,
   .regular ⟨.polynomial 25,[235, 1, 0, 50, 190],⟨areaIndex (0,2,5),true,(20323/100000)⟩⟩, .regular ⟨.polynomial 30,[237, 21, 225, 219, 16, 7, 189],⟨areaIndex (0,3,7),true,(2778/15625)⟩⟩,
   .regular ⟨.polynomial 27,[10, 203, 2, 27, 1, 208, 172],⟨areaIndex (0,4,8),true,(223941/1000000)⟩⟩, .regular ⟨.polynomial 28,[233, 1, 61],⟨areaIndex (0,2,3),true,(202107/500000)⟩⟩,
   .regular ⟨.polynomial 29,[231, 1, 210],⟨areaIndex (0,3,4),true,(409941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[203, 219, 228, 23, 0, 225, 210],⟨areaIndex (3,4,7),true,(370019/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(370019/1000000)⟩, ⟨areaIndex (0,3,4),true,(409941/1000000)⟩, ⟨areaIndex (0,2,3),true,(202107/500000)⟩,
   ⟨areaIndex (0,4,8),true,(223941/1000000)⟩, ⟨areaIndex (0,3,7),true,(2778/15625)⟩, ⟨areaIndex (0,2,5),true,(20323/100000)⟩,
   ⟨areaIndex (0,3,5),true,(85101/200000)⟩, ⟨areaIndex (2,3,5),true,(175019/250000)⟩, ⟨areaIndex (2,3,4),true,(175019/250000)⟩,
   ⟨areaIndex (0,5,8),true,(47901/200000)⟩, ⟨areaIndex (2,3,8),true,(137247/1000000)⟩, ⟨areaIndex (3,7,8),true,(50113/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[203, 214, 229, 236, 233, 10, 208],⟨areaIndex (3,7,8),true,(100227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[203, 213, 4, 234, 3, 9],⟨areaIndex (2,3,8),true,(549/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[195, 2, 219, 66, 58, 227, 223],⟨areaIndex (1,5,7),true,(32501/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[196, 215, 34, 1, 8, 9, 235],⟨areaIndex (0,5,8),true,(239727/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[219, 3],⟨areaIndex (2,3,4),true,(700077/1000000)⟩⟩, .regular ⟨.polynomial 17,[220, 4],⟨areaIndex (2,3,5),true,(700077/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[239, 2, 216],⟨areaIndex (0,3,5),true,(425727/1000000)⟩⟩, .regular ⟨.polynomial 4,[9, 219, 240, 2, 209],⟨areaIndex (2,3,8),true,(137251/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[249, 2, 1, 64, 204],⟨areaIndex (0,2,5),true,(101651/500000)⟩⟩, .regular ⟨.polynomial 30,[251, 35, 239, 233, 30, 9, 203],⟨areaIndex (0,3,7),true,(44451/250000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 217, 3, 41, 1, 222, 186],⟨areaIndex (0,4,8),true,(56009/250000)⟩⟩, .regular ⟨.polynomial 28,[247, 1, 75],⟨areaIndex (0,2,3),true,(202113/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(202113/500000)⟩, ⟨areaIndex (0,4,8),true,(56009/250000)⟩, ⟨areaIndex (0,3,7),true,(44451/250000)⟩,
   ⟨areaIndex (0,2,5),true,(101651/500000)⟩, ⟨areaIndex (2,3,8),true,(137251/1000000)⟩, ⟨areaIndex (0,3,5),true,(425727/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(700077/1000000)⟩, ⟨areaIndex (2,3,4),true,(700077/1000000)⟩, ⟨areaIndex (0,5,8),true,(239727/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(32501/125000)⟩, ⟨areaIndex (2,3,8),true,(549/4000)⟩, ⟨areaIndex (3,7,8),true,(100227/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[215, 226, 241, 248, 245, 4, 220],⟨areaIndex (3,7,8),true,(25057/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[215, 225, 2, 246, 1, 8],⟨areaIndex (2,3,8),true,(34313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[215, 224, 10, 247, 38, 238, 11],⟨areaIndex (1,7,8),true,(23219/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[208, 227, 46, 1, 6, 8, 247],⟨areaIndex (0,5,8),true,(9593/40000)⟩⟩,
   .regular ⟨.polynomial 16,[231, 3],⟨areaIndex (2,3,4),true,(350039/500000)⟩⟩, .regular ⟨.polynomial 20,[250, 1, 227],⟨areaIndex (0,3,5),true,(17033/40000)⟩⟩,
   .regular ⟨.polynomial 31,[246, 3, 233],⟨areaIndex (1,2,8),true,(60419/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(60419/200000)⟩, ⟨areaIndex (0,3,5),true,(17033/40000)⟩, ⟨areaIndex (2,3,4),true,(350039/500000)⟩,
   ⟨areaIndex (0,5,8),true,(9593/40000)⟩, ⟨areaIndex (1,7,8),true,(23219/200000)⟩, ⟨areaIndex (2,3,8),true,(34313/250000)⟩,
   ⟨areaIndex (3,7,8),true,(25057/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(3097/10000)⟩, ⟨areaIndex (0,3,5),true,(17033/40000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(159711/500000)⟩, ⟨areaIndex (1,2,8),true,(60419/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(77481/250000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(350039/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(21537/62500)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state17.contains) = true := by decide +kernel
  intro e he
  exact hb18 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmppmmStage1
