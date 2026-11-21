module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121299/1000000),(589931/1000000)), ((52917/500000),(589857/1000000)), ((93/250),(87253/100000)), ((41603/100000),(907/1000)), ((158757/500000),(863349/1000000)), ((619519/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((211759/500000),(907/1000)), ((121299/1000000),(190323/250000)), ((52917/500000),(607809/1000000)), ((168367/500000),(211909/250000)), ((394283/500000),(1)), ((177419/1000000),(745677/1000000))]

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
  [⟨areaIndex (2,5,9),false,(226347961/250000000)⟩, ⟨areaIndex (2,4,9),false,(334314478511/500000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(338709401/500000000)⟩, ⟨areaIndex (1,8,9),false,(94740911447/125000000000)⟩, ⟨areaIndex (1,5,9),false,(486541989809/500000000000)⟩,
   ⟨areaIndex (1,4,5),false,(863349/1000000)⟩, ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩, ⟨areaIndex (0,5,9),false,(878701/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(758625629649/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,9),false,(340899434161/500000000000)⟩, ⟨areaIndex (0,1,3),false,(776956369133/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(158757/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(169928509767/500000000000)⟩,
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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (226347961/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (334314478511/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (338709401/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (94740911447/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (486541989809/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (863349/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (758625629649/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (340899434161/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (776956369133/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (158757/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (169928509767/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation3 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 1 2 3 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 8 1 4 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 0 2 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 7 2 3 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 3 5 7 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 9 1 3 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 8 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 8 9 2 3 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,1,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,4,5,8)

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

def relation31 : Relation := .fan (1,3,5) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,5,7) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,3,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,3,5) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,5,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,8,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 0 4 2 3 5 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 5 0 1 3 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 5 0 4 8 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 5 1 3 7 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 3 7 1 2 5 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 4 7 1 2 3 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 4 8 0 2 3 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,3,4,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,3,4,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,3,5,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,4,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 0 3 4 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,3,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,3,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 29, 22],⟨areaIndex (2,3,8),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[1, 28, 17],⟨areaIndex (2,5,7),false,(22481/31250)⟩⟩,
   .regular ⟨.polynomial 2,[2, 31, 17],⟨areaIndex (2,8,9),false,(22481/31250)⟩⟩, .regular ⟨.polynomial 3,[63, 40, 61, 49, 15],⟨areaIndex (1,2,5),true,(107349/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 47, 58, 48, 17],⟨areaIndex (3,5,7),true,(23293/200000)⟩⟩, .regular ⟨.polynomial 5,[40, 28, 38, 31, 8],⟨areaIndex (3,5,9),true,(108043/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[64, 34, 55, 2, 11],⟨areaIndex (0,2,5),true,(48553/500000)⟩⟩, .regular ⟨.polynomial 7,[39, 1, 35, 33, 9],⟨areaIndex (4,5,9),true,(102389/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 25, 37, 3, 6],⟨areaIndex (3,5,8),true,(104773/1000000)⟩⟩, .regular ⟨.polynomial 9,[38, 25, 37, 26, 7],⟨areaIndex (5,8,9),true,(5087/50000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 2, 38, 33, 11],⟨areaIndex (3,5,9),true,(11077/100000)⟩⟩, .regular ⟨.polynomial 11,[6, 71, 41, 70, 45, 69, 13],⟨areaIndex (0,1,7),true,(12601/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(12601/125000)⟩, ⟨areaIndex (3,5,9),true,(11077/100000)⟩, ⟨areaIndex (5,8,9),true,(5087/50000)⟩,
   ⟨areaIndex (3,5,8),true,(104773/1000000)⟩, ⟨areaIndex (4,5,9),true,(102389/1000000)⟩, ⟨areaIndex (0,2,5),true,(48553/500000)⟩,
   ⟨areaIndex (3,5,9),true,(108043/1000000)⟩, ⟨areaIndex (3,5,7),true,(23293/200000)⟩, ⟨areaIndex (1,2,5),true,(107349/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(22481/31250)⟩, ⟨areaIndex (2,5,7),false,(22481/31250)⟩, ⟨areaIndex (2,3,8),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[4, 69, 49, 64, 52, 62, 18],⟨areaIndex (0,8,9),true,(362/3125)⟩⟩, .regular ⟨.polynomial 13,[6, 56, 43, 72, 64, 61, 20],⟨areaIndex (0,2,7),true,(5697/50000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 61, 42, 57, 47, 53, 16],⟨areaIndex (1,7,9),true,(52201/500000)⟩⟩, .regular ⟨.polynomial 15,[32, 48, 29, 50, 5, 49, 14],⟨areaIndex (5,7,9),true,(53023/500000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 62, 55, 49, 59, 44, 23],⟨areaIndex (2,7,9),true,(102327/1000000)⟩⟩, .regular ⟨.polynomial 17,[76, 36, 61, 69, 75, 41, 27],⟨areaIndex (1,4,8),true,(112823/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[53, 32, 48, 38, 52, 8, 15],⟨areaIndex (3,5,7),true,(138937/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 73, 62],⟨areaIndex (0,1,3),true,(35851/125000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 74, 54],⟨areaIndex (0,2,3),true,(14997/50000)⟩⟩, .regular ⟨.polynomial 21,[3, 59, 40],⟨areaIndex (1,4,5),true,(298823/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[53, 5, 40],⟨areaIndex (2,4,9),true,(288327/1000000)⟩⟩, .regular ⟨.polynomial 23,[76],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(288327/1000000)⟩, ⟨areaIndex (1,4,5),true,(298823/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(14997/50000)⟩, ⟨areaIndex (0,1,3),true,(35851/125000)⟩, ⟨areaIndex (3,5,7),true,(138937/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(112823/1000000)⟩, ⟨areaIndex (2,7,9),true,(102327/1000000)⟩, ⟨areaIndex (5,7,9),true,(53023/500000)⟩,
   ⟨areaIndex (1,7,9),true,(52201/500000)⟩, ⟨areaIndex (0,2,7),true,(5697/50000)⟩, ⟨areaIndex (0,8,9),true,(362/3125)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 25,[61],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[39, 69, 80, 14, 84, 33],⟨areaIndex (1,5,7),false,(741987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[40, 70, 81, 15, 80, 5, 53],⟨areaIndex (4,5,7),true,(1399/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[37, 47, 78, 80, 8, 73, 72],⟨areaIndex (1,3,8),true,(20677/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[38, 48, 79, 81, 17, 70, 68],⟨areaIndex (1,7,8),true,(58379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[39, 49, 80, 82, 9, 66, 65],⟨areaIndex (2,3,8),true,(332441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[40, 50, 81, 83, 17, 62, 61],⟨areaIndex (2,7,8),true,(3699/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[41, 51, 82, 84, 86, 57, 13],⟨areaIndex (3,7,8),true,(98631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[41, 23, 20, 83, 93, 29, 79],⟨areaIndex (1,2,8),true,(94891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[41, 15, 73, 77, 80, 67, 62],⟨areaIndex (2,7,9),true,(18681/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[42, 26, 73, 6, 81, 68, 63],⟨areaIndex (2,8,9),true,(146903/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(146903/500000)⟩, ⟨areaIndex (2,7,9),true,(18681/125000)⟩, ⟨areaIndex (1,2,8),true,(94891/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(98631/1000000)⟩, ⟨areaIndex (2,7,8),true,(3699/31250)⟩, ⟨areaIndex (2,3,8),true,(332441/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(58379/500000)⟩, ⟨areaIndex (1,3,8),true,(20677/62500)⟩, ⟨areaIndex (4,5,7),true,(1399/10000)⟩,
   ⟨areaIndex (1,5,7),false,(741987/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[9, 53, 6, 74, 81, 62, 61],⟨areaIndex (3,4,8),true,(116313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[41, 51, 22, 7, 82, 0, 60],⟨areaIndex (3,4,7),true,(59517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[42, 52, 23, 8, 82, 29, 27],⟨areaIndex (3,5,7),true,(44499/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[42, 1, 70, 73, 5, 10, 21],⟨areaIndex (1,7,8),true,(8109/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 1, 70, 74, 100, 20, 98],⟨areaIndex (0,1,7),true,(19077/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[16, 2, 71, 75, 20, 17],⟨areaIndex (0,2,7),true,(120871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[17, 3, 72, 76, 17],⟨areaIndex (2,5,7),false,(159001/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[18, 34, 72, 12, 22, 19],⟨areaIndex (0,2,8),true,(26603/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[45, 62, 9, 75, 0, 96, 31],⟨areaIndex (0,7,8),true,(50871/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 62, 13, 74, 81, 71, 7],⟨areaIndex (3,4,8),true,(31001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 63, 14, 75, 81, 7],⟨areaIndex (3,5,8),true,(31877/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[4, 64, 15, 76, 24, 39, 65],⟨areaIndex (4,8,9),true,(123309/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(123309/1000000)⟩, ⟨areaIndex (3,5,8),true,(31877/250000)⟩, ⟨areaIndex (3,4,8),true,(31001/250000)⟩,
   ⟨areaIndex (0,7,8),true,(50871/500000)⟩, ⟨areaIndex (0,2,8),true,(26603/200000)⟩, ⟨areaIndex (2,5,7),false,(159001/250000)⟩,
   ⟨areaIndex (0,2,7),true,(120871/1000000)⟩, ⟨areaIndex (0,1,7),true,(19077/125000)⟩, ⟨areaIndex (1,7,8),true,(8109/62500)⟩,
   ⟨areaIndex (3,5,7),true,(44499/250000)⟩, ⟨areaIndex (3,4,7),true,(59517/500000)⟩, ⟨areaIndex (3,4,8),true,(116313/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[5, 65, 16, 77, 76, 32],⟨areaIndex (5,8,9),true,(116987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[49, 0, 13, 78, 95, 54],⟨areaIndex (1,8,9),false,(735381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[50, 1, 14, 79, 50],⟨areaIndex (2,8,9),false,(139081/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 65, 16, 19, 87, 5, 74],⟨areaIndex (3,4,7),true,(124537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 66, 17, 20, 87, 5, 41],⟨areaIndex (3,5,7),true,(38473/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[2, 67, 18, 21, 81, 4],⟨areaIndex (5,7,9),true,(117953/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 71],⟨areaIndex (1,3,5),true,(698481/1000000)⟩⟩, .regular ⟨.polynomial 27,[22, 72],⟨areaIndex (2,3,5),true,(698481/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 110, 99],⟨areaIndex (0,1,3),true,(42327/125000)⟩⟩, .regular ⟨.polynomial 29,[15, 111, 91],⟨areaIndex (0,2,3),true,(306871/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[108, 13, 75],⟨areaIndex (0,5,7),true,(143871/500000)⟩⟩, .regular ⟨.polynomial 31,[66, 102, 6],⟨areaIndex (1,5,7),false,(704793/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(704793/1000000)⟩, ⟨areaIndex (0,5,7),true,(143871/500000)⟩, ⟨areaIndex (0,2,3),true,(306871/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(42327/125000)⟩, ⟨areaIndex (2,3,5),true,(698481/1000000)⟩, ⟨areaIndex (1,3,5),true,(698481/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(117953/1000000)⟩, ⟨areaIndex (3,5,7),true,(38473/200000)⟩, ⟨areaIndex (3,4,7),true,(124537/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(139081/200000)⟩, ⟨areaIndex (1,8,9),false,(735381/1000000)⟩, ⟨areaIndex (5,8,9),true,(116987/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 32,[98, 20, 77],⟨areaIndex (1,5,7),true,(9867/31250)⟩⟩, .regular ⟨.polynomial 33,[95, 92, 9],⟨areaIndex (2,3,4),true,(310537/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[37, 96, 9],⟨areaIndex (2,5,7),false,(124327/200000)⟩⟩, .regular ⟨.polynomial 0,[38, 92, 16],⟨areaIndex (2,3,8),false,(171623/250000)⟩⟩,
   .regular ⟨.polynomial 35,[93, 32, 81],⟨areaIndex (2,5,7),true,(19023/62500)⟩⟩, .regular ⟨.polynomial 36,[33, 30, 79],⟨areaIndex (2,8,9),true,(22551/62500)⟩⟩,
   .regular ⟨.polynomial 37,[126, 94, 42, 112, 77],⟨areaIndex (1,2,5),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 38,[123, 93, 120, 5, 41],⟨areaIndex (0,3,4),true,(164003/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[100, 57, 96, 94, 43],⟨areaIndex (4,5,9),true,(109937/1000000)⟩⟩, .regular ⟨.polynomial 8,[13, 86, 98, 16, 6],⟨areaIndex (3,5,8),true,(5331/40000)⟩⟩,
   .regular ⟨.polynomial 9,[99, 16, 98, 87, 7],⟨areaIndex (5,8,9),true,(1898/15625)⟩⟩, .regular ⟨.polynomial 10,[104, 2, 99, 94, 72],⟨areaIndex (3,5,9),true,(5591/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(5591/50000)⟩, ⟨areaIndex (5,8,9),true,(1898/15625)⟩, ⟨areaIndex (3,5,8),true,(5331/40000)⟩,
   ⟨areaIndex (4,5,9),true,(109937/1000000)⟩, ⟨areaIndex (0,3,4),true,(164003/1000000)⟩, ⟨areaIndex (1,2,5),true,(130387/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(22551/62500)⟩, ⟨areaIndex (2,5,7),true,(19023/62500)⟩, ⟨areaIndex (2,3,8),false,(171623/250000)⟩,
   ⟨areaIndex (2,5,7),false,(124327/200000)⟩, ⟨areaIndex (2,3,4),true,(310537/1000000)⟩, ⟨areaIndex (1,5,7),true,(9867/31250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 39,[0, 128, 100, 4, 105, 125, 47],⟨areaIndex (0,4,9),true,(39199/200000)⟩⟩, .regular ⟨.polynomial 13,[49, 116, 8, 16, 14, 121, 80],⟨areaIndex (0,2,7),true,(157319/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[91, 107, 88, 18, 3, 108, 10],⟨areaIndex (5,7,9),true,(61839/500000)⟩⟩, .regular ⟨.polynomial 40,[18, 10, 118, 51, 129, 8, 50],⟨areaIndex (0,1,7),true,(19451/125000)⟩⟩,
   .regular ⟨.polynomial 41,[128, 104, 28, 52, 3, 105, 50],⟨areaIndex (0,8,9),true,(81257/500000)⟩⟩, .regular ⟨.polynomial 42,[120, 105, 98, 10, 119, 12, 52],⟨areaIndex (1,7,9),true,(115737/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 99, 106, 121, 124, 25, 83],⟨areaIndex (2,3,7),true,(97173/1000000)⟩⟩, .regular ⟨.polynomial 44,[127, 51, 24, 110, 12, 27, 54],⟨areaIndex (1,4,7),true,(103867/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[22, 99, 24, 132, 56, 34, 90],⟨areaIndex (2,4,8),true,(145777/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 135, 124],⟨areaIndex (0,1,3),true,(42701/125000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 136, 3],⟨areaIndex (0,2,3),true,(86873/250000)⟩⟩, .regular ⟨.polynomial 46,[126, 3, 31],⟨areaIndex (1,3,4),true,(80351/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(80351/250000)⟩, ⟨areaIndex (0,2,3),true,(86873/250000)⟩, ⟨areaIndex (0,1,3),true,(42701/125000)⟩,
   ⟨areaIndex (2,4,8),true,(145777/1000000)⟩, ⟨areaIndex (1,4,7),true,(103867/1000000)⟩, ⟨areaIndex (2,3,7),true,(97173/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(115737/1000000)⟩, ⟨areaIndex (0,8,9),true,(81257/500000)⟩, ⟨areaIndex (0,1,7),true,(19451/125000)⟩,
   ⟨areaIndex (5,7,9),true,(61839/500000)⟩, ⟨areaIndex (0,2,7),true,(157319/1000000)⟩, ⟨areaIndex (0,4,9),true,(39199/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 47,[5, 115, 32],⟨areaIndex (2,3,4),true,(31471/100000)⟩⟩, .regular ⟨.polynomial 48,[60, 6, 32],⟨areaIndex (2,5,7),false,(308731/500000)⟩⟩,
   .regular ⟨.polynomial 49,[5, 115, 105],⟨areaIndex (2,4,5),true,(331777/1000000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,5),false,(68529/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[97, 107, 138, 140, 12, 8, 27],⟨areaIndex (1,7,8),true,(136183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[98, 108, 139, 141, 6, 4, 33],⟨areaIndex (2,3,8),true,(14631/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[99, 109, 140, 142, 16, 121, 25],⟨areaIndex (2,7,8),true,(31699/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[100, 110, 141, 143, 145, 39, 38],⟨areaIndex (3,7,8),true,(109047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[32, 109, 3, 130, 8, 118, 40],⟨areaIndex (3,4,8),true,(1273/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[43, 107, 15, 4, 9, 0, 116],⟨areaIndex (3,4,7),true,(127283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[69, 41, 29, 15, 154, 12, 152],⟨areaIndex (0,1,7),true,(176427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[70, 25, 124, 5, 12, 71],⟨areaIndex (0,2,8),true,(29629/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(29629/200000)⟩, ⟨areaIndex (0,1,7),true,(176427/1000000)⟩, ⟨areaIndex (3,4,7),true,(127283/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(1273/10000)⟩, ⟨areaIndex (3,7,8),true,(109047/1000000)⟩, ⟨areaIndex (2,7,8),true,(31699/250000)⟩,
   ⟨areaIndex (2,3,8),true,(14631/40000)⟩, ⟨areaIndex (1,7,8),true,(136183/1000000)⟩, ⟨areaIndex (2,4,5),false,(68529/100000)⟩,
   ⟨areaIndex (2,4,5),true,(331777/1000000)⟩, ⟨areaIndex (2,5,7),false,(308731/500000)⟩, ⟨areaIndex (2,3,4),true,(31471/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[97, 114, 61, 127, 0, 148, 19],⟨areaIndex (0,7,8),true,(55169/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 114, 6, 126, 12, 123, 3],⟨areaIndex (3,4,8),true,(32889/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 115, 7, 127, 42, 45],⟨areaIndex (3,5,8),true,(4193/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[13, 116, 8, 128, 127, 24],⟨areaIndex (5,8,9),true,(24631/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[100, 0, 34, 129, 100],⟨areaIndex (2,8,9),false,(689237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 115, 66, 10, 16, 3, 124],⟨areaIndex (3,4,7),true,(5251/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 116, 67, 11, 46, 3, 30],⟨areaIndex (3,5,7),true,(97913/500000)⟩⟩, .regular ⟨.polynomial 27,[11, 120],⟨areaIndex (2,3,5),true,(708897/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 158, 147],⟨areaIndex (0,1,3),true,(362427/1000000)⟩⟩, .regular ⟨.polynomial 30,[155, 8, 122],⟨areaIndex (0,5,7),true,(148169/500000)⟩⟩,
   .regular ⟨.polynomial 33,[27, 137, 4],⟨areaIndex (2,3,4),true,(40181/125000)⟩⟩, .regular ⟨.polynomial 34,[82, 28, 4],⟨areaIndex (2,5,7),false,(614001/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(614001/1000000)⟩, ⟨areaIndex (2,3,4),true,(40181/125000)⟩, ⟨areaIndex (0,5,7),true,(148169/500000)⟩,
   ⟨areaIndex (0,1,3),true,(362427/1000000)⟩, ⟨areaIndex (2,3,5),true,(708897/1000000)⟩, ⟨areaIndex (3,5,7),true,(97913/500000)⟩,
   ⟨areaIndex (3,4,7),true,(5251/40000)⟩, ⟨areaIndex (2,8,9),false,(689237/1000000)⟩, ⟨areaIndex (5,8,9),true,(24631/200000)⟩,
   ⟨areaIndex (3,5,8),true,(4193/31250)⟩, ⟨areaIndex (3,4,8),true,(32889/250000)⟩, ⟨areaIndex (0,7,8),true,(55169/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 0,[83, 137, 9],⟨areaIndex (2,3,8),false,(42489/62500)⟩⟩, .regular ⟨.polynomial 35,[138, 18, 126],⟨areaIndex (2,5,7),true,(78199/250000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 75, 124],⟨areaIndex (2,8,9),true,(92311/250000)⟩⟩, .regular ⟨.polynomial 38,[167, 137, 164, 4, 23],⟨areaIndex (0,3,4),true,(176991/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[25, 40, 140, 138, 87],⟨areaIndex (4,5,9),true,(112063/1000000)⟩⟩, .regular ⟨.polynomial 8,[9, 130, 142, 10, 5],⟨areaIndex (3,5,8),true,(68517/500000)⟩⟩,
   .regular ⟨.polynomial 9,[143, 39, 142, 131, 6],⟨areaIndex (5,8,9),true,(2477/20000)⟩⟩, .regular ⟨.polynomial 10,[148, 2, 143, 138, 116],⟨areaIndex (3,5,9),true,(22423/200000)⟩⟩,
   .regular ⟨.polynomial 13,[92, 159, 6, 11, 10, 164, 123],⟨areaIndex (0,2,7),true,(16853/100000)⟩⟩, .regular ⟨.polynomial 15,[134, 150, 131, 13, 2, 38, 8],⟨areaIndex (5,7,9),true,(63701/500000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 147, 20, 94, 170, 14, 30],⟨areaIndex (0,3,8),true,(86891/500000)⟩⟩, .regular ⟨.polynomial 43,[52, 140, 147, 162, 165, 16, 124],⟨areaIndex (2,3,7),true,(3047/31250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(3047/31250)⟩, ⟨areaIndex (0,3,8),true,(86891/500000)⟩, ⟨areaIndex (5,7,9),true,(63701/500000)⟩,
   ⟨areaIndex (0,2,7),true,(16853/100000)⟩, ⟨areaIndex (3,5,9),true,(22423/200000)⟩, ⟨areaIndex (5,8,9),true,(2477/20000)⟩,
   ⟨areaIndex (3,5,8),true,(68517/500000)⟩, ⟨areaIndex (4,5,9),true,(112063/1000000)⟩, ⟨areaIndex (0,3,4),true,(176991/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(92311/250000)⟩, ⟨areaIndex (2,5,7),true,(78199/250000)⟩, ⟨areaIndex (2,3,8),false,(42489/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[37, 139, 16, 172, 96, 22, 130],⟨areaIndex (2,4,8),true,(153577/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 175, 1],⟨areaIndex (0,2,3),true,(179517/500000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 153, 20],⟨areaIndex (2,3,4),true,(321779/1000000)⟩⟩, .regular ⟨.polynomial 48,[98, 3, 20],⟨areaIndex (2,5,7),false,(61367/100000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 153, 143],⟨areaIndex (2,4,5),true,(339577/1000000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,5),false,(678221/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,3,4),false,(660423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[136, 146, 177, 179, 5, 4, 23],⟨areaIndex (2,3,8),true,(186901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[137, 147, 178, 180, 11, 159, 18],⟨areaIndex (2,7,8),true,(32301/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[138, 148, 179, 181, 183, 27, 26],⟨areaIndex (3,7,8),true,(110297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[3, 28, 161, 10, 34, 11, 182],⟨areaIndex (0,7,8),true,(115337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[106, 28, 21, 11, 191, 26, 189],⟨areaIndex (0,1,7),true,(46479/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(46479/250000)⟩, ⟨areaIndex (0,7,8),true,(115337/1000000)⟩, ⟨areaIndex (3,7,8),true,(110297/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(32301/250000)⟩, ⟨areaIndex (2,3,8),true,(186901/500000)⟩, ⟨areaIndex (2,3,4),false,(660423/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(678221/1000000)⟩, ⟨areaIndex (2,4,5),true,(339577/1000000)⟩, ⟨areaIndex (2,5,7),false,(61367/100000)⟩,
   ⟨areaIndex (2,3,4),true,(321779/1000000)⟩, ⟨areaIndex (0,2,3),true,(179517/500000)⟩, ⟨areaIndex (2,4,8),true,(153577/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[107, 18, 161, 4, 10, 108],⟨areaIndex (0,2,8),true,(75899/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 150, 4, 162, 10, 159, 31],⟨areaIndex (3,4,8),true,(133471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 151, 5, 163, 30, 31],⟨areaIndex (3,5,8),true,(34277/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 152, 6, 164, 163, 17],⟨areaIndex (5,8,9),true,(124481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[136, 0, 25, 165, 136],⟨areaIndex (2,8,9),false,(687911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 151, 102, 8, 14, 3, 160],⟨areaIndex (3,4,7),true,(132721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 152, 103, 9, 34, 3, 22],⟨areaIndex (3,5,7),true,(12389/62500)⟩⟩, .regular ⟨.polynomial 27,[9, 156],⟨areaIndex (2,3,5),true,(710147/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 194, 183],⟨areaIndex (0,1,3),true,(92979/250000)⟩⟩, .regular ⟨.polynomial 51,[22, 191, 6],⟨areaIndex (0,3,5),true,(40389/100000)⟩⟩,
   .regular ⟨.polynomial 30,[192, 11, 159],⟨areaIndex (0,5,7),true,(301337/1000000)⟩⟩, .regular ⟨.polynomial 33,[23, 174, 5],⟨areaIndex (2,3,4),true,(12929/40000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(12929/40000)⟩, ⟨areaIndex (0,5,7),true,(301337/1000000)⟩, ⟨areaIndex (0,3,5),true,(40389/100000)⟩,
   ⟨areaIndex (0,1,3),true,(92979/250000)⟩, ⟨areaIndex (2,3,5),true,(710147/1000000)⟩, ⟨areaIndex (3,5,7),true,(12389/62500)⟩,
   ⟨areaIndex (3,4,7),true,(132721/1000000)⟩, ⟨areaIndex (2,8,9),false,(687911/1000000)⟩, ⟨areaIndex (5,8,9),true,(124481/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(34277/250000)⟩, ⟨areaIndex (3,4,8),true,(133471/1000000)⟩, ⟨areaIndex (0,2,8),true,(75899/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 34,[119, 24, 5],⟨areaIndex (2,5,7),false,(76409/125000)⟩⟩, .regular ⟨.polynomial 0,[120, 174, 10],⟨areaIndex (2,3,8),false,(169223/250000)⟩⟩,
   .regular ⟨.polynomial 35,[175, 17, 163],⟨areaIndex (2,5,7),true,(78801/250000)⟩⟩, .regular ⟨.polynomial 36,[18, 112, 161],⟨areaIndex (2,8,9),true,(92913/250000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 174, 6, 4, 123],⟨areaIndex (0,3,4),true,(90373/500000)⟩⟩, .regular ⟨.polynomial 5,[9, 172, 182, 175, 22],⟨areaIndex (3,5,9),true,(56549/500000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 167, 179, 11, 5],⟨areaIndex (3,5,8),true,(138201/1000000)⟩⟩, .regular ⟨.polynomial 9,[180, 33, 179, 168, 6],⟨areaIndex (5,8,9),true,(124969/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[128, 195, 5, 11, 9, 200, 159],⟨areaIndex (0,2,7),true,(86451/500000)⟩⟩, .regular ⟨.polynomial 15,[170, 186, 167, 13, 1, 33, 7],⟨areaIndex (5,7,9),true,(128347/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 183, 20, 130, 206, 14, 28],⟨areaIndex (0,3,8),true,(44267/250000)⟩⟩, .regular ⟨.polynomial 43,[88, 176, 183, 198, 201, 16, 160],⟨areaIndex (2,3,7),true,(97733/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(97733/1000000)⟩, ⟨areaIndex (0,3,8),true,(44267/250000)⟩, ⟨areaIndex (5,7,9),true,(128347/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(86451/500000)⟩, ⟨areaIndex (5,8,9),true,(124969/1000000)⟩, ⟨areaIndex (3,5,8),true,(138201/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(56549/500000)⟩, ⟨areaIndex (0,3,4),true,(90373/500000)⟩, ⟨areaIndex (2,8,9),true,(92913/250000)⟩,
   ⟨areaIndex (2,5,7),true,(78801/250000)⟩, ⟨areaIndex (2,3,8),false,(169223/250000)⟩, ⟨areaIndex (2,5,7),false,(76409/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 45,[34, 175, 16, 208, 132, 22, 166],⟨areaIndex (2,4,8),true,(77769/500000)⟩⟩, .regular ⟨.polynomial 20,[4, 211, 1],⟨areaIndex (0,2,3),true,(72727/200000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 189, 20],⟨areaIndex (2,3,4),true,(161727/500000)⟩⟩, .regular ⟨.polynomial 48,[134, 3, 20],⟨areaIndex (2,5,7),false,(611043/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 189, 179],⟨areaIndex (2,4,5),true,(170769/500000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,5),false,(338273/500000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,3,4),false,(329231/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[172, 182, 213, 215, 5, 4, 23],⟨areaIndex (2,3,8),true,(46973/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[173, 183, 214, 216, 11, 195, 17],⟨areaIndex (2,7,8),true,(26007/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[174, 184, 215, 217, 219, 27, 26],⟨areaIndex (3,7,8),true,(6923/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[3, 28, 197, 10, 33, 11, 218],⟨areaIndex (0,7,8),true,(4669/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[142, 28, 20, 11, 227, 26, 225],⟨areaIndex (0,1,7),true,(189929/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(189929/1000000)⟩, ⟨areaIndex (0,7,8),true,(4669/40000)⟩, ⟨areaIndex (3,7,8),true,(6923/62500)⟩,
   ⟨areaIndex (2,7,8),true,(26007/200000)⟩, ⟨areaIndex (2,3,8),true,(46973/125000)⟩, ⟨areaIndex (2,3,4),false,(329231/500000)⟩,
   ⟨areaIndex (2,4,5),false,(338273/500000)⟩, ⟨areaIndex (2,4,5),true,(170769/500000)⟩, ⟨areaIndex (2,5,7),false,(611043/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(161727/500000)⟩, ⟨areaIndex (0,2,3),true,(72727/200000)⟩, ⟨areaIndex (2,4,8),true,(77769/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[143, 17, 197, 4, 10, 144],⟨areaIndex (0,2,8),true,(152879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 186, 4, 198, 10, 195, 31],⟨areaIndex (3,4,8),true,(3353/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 187, 5, 199, 30, 31],⟨areaIndex (3,5,8),true,(34563/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 188, 6, 200, 199, 17],⟨areaIndex (5,8,9),true,(3129/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[172, 0, 24, 201, 172],⟨areaIndex (2,8,9),false,(10738/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 187, 138, 8, 14, 3, 196],⟨areaIndex (3,4,7),true,(16641/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 188, 139, 9, 34, 3, 24],⟨areaIndex (3,5,7),true,(49841/250000)⟩⟩, .regular ⟨.polynomial 27,[9, 192],⟨areaIndex (2,3,5),true,(355309/500000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 230, 219],⟨areaIndex (0,1,3),true,(375929/1000000)⟩⟩, .regular ⟨.polynomial 51,[22, 227, 6],⟨areaIndex (0,3,5),true,(1276/3125)⟩⟩,
   .regular ⟨.polynomial 30,[228, 11, 195],⟨areaIndex (0,5,7),true,(12109/40000)⟩⟩, .regular ⟨.polynomial 33,[23, 210, 5],⟨areaIndex (2,3,4),true,(323861/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(323861/1000000)⟩, ⟨areaIndex (0,5,7),true,(12109/40000)⟩, ⟨areaIndex (0,3,5),true,(1276/3125)⟩,
   ⟨areaIndex (0,1,3),true,(375929/1000000)⟩, ⟨areaIndex (2,3,5),true,(355309/500000)⟩, ⟨areaIndex (3,5,7),true,(49841/250000)⟩,
   ⟨areaIndex (3,4,7),true,(16641/125000)⟩, ⟨areaIndex (2,8,9),false,(10738/15625)⟩, ⟨areaIndex (5,8,9),true,(3129/25000)⟩,
   ⟨areaIndex (3,5,8),true,(34563/250000)⟩, ⟨areaIndex (3,4,8),true,(3353/25000)⟩, ⟨areaIndex (0,2,8),true,(152879/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 34,[155, 24, 5],⟨areaIndex (2,5,7),false,(609903/1000000)⟩⟩, .regular ⟨.polynomial 0,[156, 210, 10],⟨areaIndex (2,3,8),false,(168937/250000)⟩⟩,
   .regular ⟨.polynomial 35,[211, 17, 199],⟨areaIndex (2,5,7),true,(63207/200000)⟩⟩, .regular ⟨.polynomial 36,[18, 148, 197],⟨areaIndex (2,8,9),true,(372483/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 210, 6, 4, 159],⟨areaIndex (0,3,4),true,(183083/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 208, 218, 211, 22],⟨areaIndex (3,5,9),true,(113501/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 203, 215, 11, 5],⟨areaIndex (3,5,8),true,(138757/1000000)⟩⟩, .regular ⟨.polynomial 9,[216, 33, 215, 204, 6],⟨areaIndex (5,8,9),true,(62697/500000)⟩⟩,
   .regular ⟨.polynomial 13,[164, 231, 5, 11, 9, 236, 195],⟨areaIndex (0,2,7),true,(1397/8000)⟩⟩, .regular ⟨.polynomial 15,[206, 222, 203, 13, 1, 33, 7],⟨areaIndex (5,7,9),true,(128733/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 219, 20, 166, 242, 14, 28],⟨areaIndex (0,3,8),true,(2227/12500)⟩⟩, .regular ⟨.polynomial 43,[124, 212, 219, 234, 237, 16, 196],⟨areaIndex (2,3,7),true,(48921/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(48921/500000)⟩, ⟨areaIndex (0,3,8),true,(2227/12500)⟩, ⟨areaIndex (5,7,9),true,(128733/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(1397/8000)⟩, ⟨areaIndex (5,8,9),true,(62697/500000)⟩, ⟨areaIndex (3,5,8),true,(138757/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(113501/1000000)⟩, ⟨areaIndex (0,3,4),true,(183083/1000000)⟩, ⟨areaIndex (2,8,9),true,(372483/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(63207/200000)⟩, ⟨areaIndex (2,3,8),false,(168937/250000)⟩, ⟨areaIndex (2,5,7),false,(609903/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 45,[34, 211, 16, 244, 168, 22, 202],⟨areaIndex (2,4,8),true,(156281/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 247, 1],⟨areaIndex (0,2,3),true,(365467/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 225, 20],⟨areaIndex (2,3,4),true,(32397/100000)⟩⟩, .regular ⟨.polynomial 48,[170, 3, 20],⟨areaIndex (2,5,7),false,(304897/500000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 225, 215],⟨areaIndex (2,4,5),true,(342281/1000000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,5),false,(67603/100000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,3,4),false,(657719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[208, 218, 249, 251, 5, 4, 23],⟨areaIndex (2,3,8),true,(47057/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[209, 219, 250, 252, 11, 231, 17],⟨areaIndex (2,7,8),true,(32587/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[210, 220, 251, 253, 255, 27, 26],⟨areaIndex (3,7,8),true,(55479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[3, 28, 233, 10, 33, 11, 254],⟨areaIndex (0,7,8),true,(117161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[178, 28, 20, 11, 263, 26, 261],⟨areaIndex (0,1,7),true,(191583/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(191583/1000000)⟩, ⟨areaIndex (0,7,8),true,(117161/1000000)⟩, ⟨areaIndex (3,7,8),true,(55479/500000)⟩,
   ⟨areaIndex (2,7,8),true,(32587/250000)⟩, ⟨areaIndex (2,3,8),true,(47057/125000)⟩, ⟨areaIndex (2,3,4),false,(657719/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(67603/100000)⟩, ⟨areaIndex (2,4,5),true,(342281/1000000)⟩, ⟨areaIndex (2,5,7),false,(304897/500000)⟩,
   ⟨areaIndex (2,3,4),true,(32397/100000)⟩, ⟨areaIndex (0,2,3),true,(365467/1000000)⟩, ⟨areaIndex (2,4,8),true,(156281/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[179, 17, 233, 4, 10, 180],⟨areaIndex (0,2,8),true,(76637/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 222, 4, 234, 10, 231, 31],⟨areaIndex (3,4,8),true,(26869/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 223, 5, 235, 30, 31],⟨areaIndex (3,5,8),true,(138781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 224, 6, 236, 235, 17],⟨areaIndex (5,8,9),true,(5019/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[208, 0, 24, 237, 208],⟨areaIndex (2,8,9),false,(686917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 223, 174, 8, 14, 3, 232],⟨areaIndex (3,4,7),true,(26653/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 224, 175, 9, 34, 3, 24],⟨areaIndex (3,5,7),true,(199843/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 228],⟨areaIndex (2,3,5),true,(88851/125000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 266, 255],⟨areaIndex (0,1,3),true,(377583/1000000)⟩⟩, .regular ⟨.polynomial 51,[22, 263, 6],⟨areaIndex (0,3,5),true,(409941/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[264, 11, 231],⟨areaIndex (0,5,7),true,(303161/1000000)⟩⟩, .regular ⟨.polynomial 33,[23, 246, 5],⟨areaIndex (2,3,4),true,(324107/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(324107/1000000)⟩, ⟨areaIndex (0,5,7),true,(303161/1000000)⟩, ⟨areaIndex (0,3,5),true,(409941/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(377583/1000000)⟩, ⟨areaIndex (2,3,5),true,(88851/125000)⟩, ⟨areaIndex (3,5,7),true,(199843/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(26653/200000)⟩, ⟨areaIndex (2,8,9),false,(686917/1000000)⟩, ⟨areaIndex (5,8,9),true,(5019/40000)⟩,
   ⟨areaIndex (3,5,8),true,(138781/1000000)⟩, ⟨areaIndex (3,4,8),true,(26869/200000)⟩, ⟨areaIndex (0,2,8),true,(76637/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[191, 24, 5],⟨areaIndex (2,5,7),false,(121863/200000)⟩⟩, .regular ⟨.polynomial 0,[192, 246, 10],⟨areaIndex (2,3,8),false,(675219/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[247, 17, 235],⟨areaIndex (2,5,7),true,(79087/250000)⟩⟩, .regular ⟨.polynomial 36,[18, 184, 233],⟨areaIndex (2,8,9),true,(93199/250000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 246, 6, 4, 195],⟨areaIndex (0,3,4),true,(183961/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 244, 254, 247, 22],⟨areaIndex (3,5,9),true,(14207/125000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 239, 251, 11, 5],⟨areaIndex (3,5,8),true,(138993/1000000)⟩⟩, .regular ⟨.polynomial 9,[252, 33, 251, 240, 6],⟨areaIndex (5,8,9),true,(62787/500000)⟩⟩,
   .regular ⟨.polynomial 13,[200, 267, 5, 11, 9, 272, 231],⟨areaIndex (0,2,7),true,(87657/500000)⟩⟩, .regular ⟨.polynomial 15,[242, 258, 239, 13, 1, 33, 7],⟨areaIndex (5,7,9),true,(128907/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 255, 20, 202, 278, 14, 28],⟨areaIndex (0,3,8),true,(22317/125000)⟩⟩, .regular ⟨.polynomial 43,[160, 248, 255, 270, 273, 16, 232],⟨areaIndex (2,3,7),true,(3059/31250)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(3059/31250)⟩, ⟨areaIndex (0,3,8),true,(22317/125000)⟩, ⟨areaIndex (5,7,9),true,(128907/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(87657/500000)⟩, ⟨areaIndex (5,8,9),true,(62787/500000)⟩, ⟨areaIndex (3,5,8),true,(138993/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(14207/125000)⟩, ⟨areaIndex (0,3,4),true,(183961/1000000)⟩, ⟨areaIndex (2,8,9),true,(93199/250000)⟩,
   ⟨areaIndex (2,5,7),true,(79087/250000)⟩, ⟨areaIndex (2,3,8),false,(675219/1000000)⟩, ⟨areaIndex (2,5,7),false,(121863/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 45,[34, 247, 16, 280, 204, 22, 238],⟨areaIndex (2,4,8),true,(156567/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 283, 1],⟨areaIndex (0,2,3),true,(183101/500000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 261, 20],⟨areaIndex (2,3,4),true,(324153/1000000)⟩⟩, .regular ⟨.polynomial 48,[206, 3, 20],⟨areaIndex (2,5,7),false,(609269/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 261, 251],⟨areaIndex (2,4,5),true,(342567/1000000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,5),false,(675847/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,3,4),false,(657433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[244, 254, 285, 287, 5, 4, 23],⟨areaIndex (2,3,8),true,(376707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[245, 255, 286, 288, 11, 267, 17],⟨areaIndex (2,7,8),true,(130471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[246, 256, 287, 289, 291, 27, 26],⟨areaIndex (3,7,8),true,(111033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[3, 28, 269, 10, 33, 11, 290],⟨areaIndex (0,7,8),true,(117317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[214, 28, 20, 11, 299, 26, 297],⟨areaIndex (0,1,7),true,(96129/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(96129/500000)⟩, ⟨areaIndex (0,7,8),true,(117317/1000000)⟩, ⟨areaIndex (3,7,8),true,(111033/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(130471/1000000)⟩, ⟨areaIndex (2,3,8),true,(376707/1000000)⟩, ⟨areaIndex (2,3,4),false,(657433/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(675847/1000000)⟩, ⟨areaIndex (2,4,5),true,(342567/1000000)⟩, ⟨areaIndex (2,5,7),false,(609269/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(324153/1000000)⟩, ⟨areaIndex (0,2,3),true,(183101/500000)⟩, ⟨areaIndex (2,4,8),true,(156567/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[215, 17, 269, 4, 10, 216],⟨areaIndex (0,2,8),true,(76713/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 258, 4, 270, 10, 267, 31],⟨areaIndex (3,4,8),true,(134429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 259, 5, 271, 30, 31],⟨areaIndex (3,5,8),true,(139003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 260, 6, 272, 271, 17],⟨areaIndex (5,8,9),true,(12561/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[244, 0, 24, 273, 244],⟨areaIndex (2,8,9),false,(343391/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 259, 210, 8, 14, 3, 268],⟨areaIndex (3,4,7),true,(33329/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 260, 211, 9, 34, 3, 24],⟨areaIndex (3,5,7),true,(100017/500000)⟩⟩, .regular ⟨.polynomial 27,[9, 264],⟨areaIndex (2,3,5),true,(710883/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 302, 291],⟨areaIndex (0,1,3),true,(189129/500000)⟩⟩, .regular ⟨.polynomial 51,[22, 299, 6],⟨areaIndex (0,3,5),true,(410539/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[300, 11, 267],⟨areaIndex (0,5,7),true,(303317/1000000)⟩⟩, .regular ⟨.polynomial 33,[23, 282, 5],⟨areaIndex (2,3,4),true,(81051/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(81051/250000)⟩, ⟨areaIndex (0,5,7),true,(303317/1000000)⟩, ⟨areaIndex (0,3,5),true,(410539/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(189129/500000)⟩, ⟨areaIndex (2,3,5),true,(710883/1000000)⟩, ⟨areaIndex (3,5,7),true,(100017/500000)⟩,
   ⟨areaIndex (3,4,7),true,(33329/250000)⟩, ⟨areaIndex (2,8,9),false,(343391/500000)⟩, ⟨areaIndex (5,8,9),true,(12561/100000)⟩,
   ⟨areaIndex (3,5,8),true,(139003/1000000)⟩, ⟨areaIndex (3,4,8),true,(134429/1000000)⟩, ⟨areaIndex (0,2,8),true,(76713/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 34,[227, 24, 5],⟨areaIndex (2,5,7),false,(304539/500000)⟩⟩, .regular ⟨.polynomial 0,[228, 282, 10],⟨areaIndex (2,3,8),false,(674997/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[283, 17, 271],⟨areaIndex (2,5,7),true,(316471/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 220, 269],⟨areaIndex (2,8,9),true,(372919/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 282, 6, 4, 231],⟨areaIndex (0,3,4),true,(92147/500000)⟩⟩, .regular ⟨.polynomial 5,[9, 280, 290, 283, 22],⟨areaIndex (3,5,9),true,(28429/250000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 275, 287, 11, 5],⟨areaIndex (3,5,8),true,(139087/1000000)⟩⟩, .regular ⟨.polynomial 9,[288, 33, 287, 276, 6],⟨areaIndex (5,8,9),true,(125649/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[236, 303, 5, 11, 9, 308, 267],⟨areaIndex (0,2,7),true,(175591/1000000)⟩⟩, .regular ⟨.polynomial 15,[278, 294, 275, 13, 1, 33, 7],⟨areaIndex (5,7,9),true,(128979/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 291, 20, 238, 314, 14, 28],⟨areaIndex (0,3,8),true,(7147/40000)⟩⟩, .regular ⟨.polynomial 43,[196, 284, 291, 306, 309, 16, 268],⟨areaIndex (2,3,7),true,(48953/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(48953/500000)⟩, ⟨areaIndex (0,3,8),true,(7147/40000)⟩, ⟨areaIndex (5,7,9),true,(128979/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(175591/1000000)⟩, ⟨areaIndex (5,8,9),true,(125649/1000000)⟩, ⟨areaIndex (3,5,8),true,(139087/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(28429/250000)⟩, ⟨areaIndex (0,3,4),true,(92147/500000)⟩, ⟨areaIndex (2,8,9),true,(372919/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(316471/1000000)⟩, ⟨areaIndex (2,3,8),false,(674997/1000000)⟩, ⟨areaIndex (2,5,7),false,(304539/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 45,[34, 283, 16, 316, 240, 22, 274],⟨areaIndex (2,4,8),true,(156679/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 319, 1],⟨areaIndex (0,2,3),true,(366497/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 297, 20],⟨areaIndex (2,3,4),true,(162111/500000)⟩⟩, .regular ⟨.polynomial 48,[242, 3, 20],⟨areaIndex (2,5,7),false,(30453/50000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 297, 287],⟨areaIndex (2,4,5),true,(342679/1000000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,5),false,(337889/500000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,3,4),false,(657321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[280, 290, 321, 323, 5, 4, 23],⟨areaIndex (2,3,8),true,(75361/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[281, 291, 322, 324, 11, 303, 17],⟨areaIndex (2,7,8),true,(3263/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[282, 292, 323, 325, 327, 27, 26],⟨areaIndex (3,7,8),true,(111063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[3, 28, 305, 10, 33, 11, 326],⟨areaIndex (0,7,8),true,(117377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[250, 28, 20, 11, 335, 26, 333],⟨areaIndex (0,1,7),true,(48133/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(48133/250000)⟩, ⟨areaIndex (0,7,8),true,(117377/1000000)⟩, ⟨areaIndex (3,7,8),true,(111063/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(3263/25000)⟩, ⟨areaIndex (2,3,8),true,(75361/200000)⟩, ⟨areaIndex (2,3,4),false,(657321/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(337889/500000)⟩, ⟨areaIndex (2,4,5),true,(342679/1000000)⟩, ⟨areaIndex (2,5,7),false,(30453/50000)⟩,
   ⟨areaIndex (2,3,4),true,(162111/500000)⟩, ⟨areaIndex (0,2,3),true,(366497/1000000)⟩, ⟨areaIndex (2,4,8),true,(156679/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[251, 17, 305, 4, 10, 252],⟨areaIndex (0,2,8),true,(153487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 294, 4, 306, 10, 303, 31],⟨areaIndex (3,4,8),true,(67231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 295, 5, 307, 30, 31],⟨areaIndex (3,5,8),true,(139091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 296, 6, 308, 307, 17],⟨areaIndex (5,8,9),true,(3927/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[280, 0, 24, 309, 280],⟨areaIndex (2,8,9),false,(85841/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 295, 246, 8, 14, 3, 304],⟨areaIndex (3,4,7),true,(16667/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 296, 247, 9, 34, 3, 24],⟨areaIndex (3,5,7),true,(200109/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 300],⟨areaIndex (2,3,5),true,(710913/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 338, 327],⟨areaIndex (0,1,3),true,(94633/250000)⟩⟩, .regular ⟨.polynomial 51,[22, 335, 6],⟨areaIndex (0,3,5),true,(205383/500000)⟩⟩,
   .regular ⟨.polynomial 30,[336, 11, 303],⟨areaIndex (0,5,7),true,(303377/1000000)⟩⟩, .regular ⟨.polynomial 33,[23, 318, 5],⟨areaIndex (2,3,4),true,(162121/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(162121/500000)⟩, ⟨areaIndex (0,5,7),true,(303377/1000000)⟩, ⟨areaIndex (0,3,5),true,(205383/500000)⟩,
   ⟨areaIndex (0,1,3),true,(94633/250000)⟩, ⟨areaIndex (2,3,5),true,(710913/1000000)⟩, ⟨areaIndex (3,5,7),true,(200109/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(16667/125000)⟩, ⟨areaIndex (2,8,9),false,(85841/125000)⟩, ⟨areaIndex (5,8,9),true,(3927/31250)⟩,
   ⟨areaIndex (3,5,8),true,(139091/1000000)⟩, ⟨areaIndex (3,4,8),true,(67231/500000)⟩, ⟨areaIndex (0,2,8),true,(153487/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 34,[263, 24, 5],⟨areaIndex (2,5,7),false,(121797/200000)⟩⟩, .regular ⟨.polynomial 0,[264, 318, 10],⟨areaIndex (2,3,8),false,(674909/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[319, 17, 307],⟨areaIndex (2,5,7),true,(7913/25000)⟩⟩, .regular ⟨.polynomial 36,[18, 256, 305],⟨areaIndex (2,8,9),true,(46621/125000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 318, 6, 4, 267],⟨areaIndex (0,3,4),true,(184423/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 316, 326, 319, 22],⟨areaIndex (3,5,9),true,(5687/50000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 311, 323, 11, 5],⟨areaIndex (3,5,8),true,(1113/8000)⟩⟩, .regular ⟨.polynomial 9,[324, 33, 323, 312, 6],⟨areaIndex (5,8,9),true,(125679/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[272, 339, 5, 11, 9, 344, 303],⟨areaIndex (0,2,7),true,(175703/1000000)⟩⟩, .regular ⟨.polynomial 15,[314, 330, 311, 13, 1, 33, 7],⟨areaIndex (5,7,9),true,(129007/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 327, 20, 274, 350, 14, 28],⟨areaIndex (0,3,8),true,(178729/1000000)⟩⟩, .regular ⟨.polynomial 43,[232, 320, 327, 342, 345, 16, 304],⟨areaIndex (2,3,7),true,(97913/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(97913/1000000)⟩, ⟨areaIndex (0,3,8),true,(178729/1000000)⟩, ⟨areaIndex (5,7,9),true,(129007/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(175703/1000000)⟩, ⟨areaIndex (5,8,9),true,(125679/1000000)⟩, ⟨areaIndex (3,5,8),true,(1113/8000)⟩,
   ⟨areaIndex (3,5,9),true,(5687/50000)⟩, ⟨areaIndex (0,3,4),true,(184423/1000000)⟩, ⟨areaIndex (2,8,9),true,(46621/125000)⟩,
   ⟨areaIndex (2,5,7),true,(7913/25000)⟩, ⟨areaIndex (2,3,8),false,(674909/1000000)⟩, ⟨areaIndex (2,5,7),false,(121797/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 45,[34, 319, 16, 352, 276, 22, 310],⟨areaIndex (2,4,8),true,(39181/250000)⟩⟩, .regular ⟨.polynomial 20,[4, 355, 1],⟨areaIndex (0,2,3),true,(45827/125000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 333, 20],⟨areaIndex (2,3,4),true,(324249/1000000)⟩⟩, .regular ⟨.polynomial 48,[278, 3, 20],⟨areaIndex (2,5,7),false,(304489/500000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 333, 323],⟨areaIndex (2,4,5),true,(85681/250000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,5),false,(675751/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,3,4),false,(164319/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[316, 326, 357, 359, 5, 4, 23],⟨areaIndex (2,3,8),true,(376843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[317, 327, 358, 360, 11, 339, 17],⟨areaIndex (2,7,8),true,(130539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[318, 328, 359, 361, 363, 27, 26],⟨areaIndex (3,7,8),true,(4443/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[3, 28, 341, 10, 33, 11, 362],⟨areaIndex (0,7,8),true,(587/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[286, 28, 20, 11, 371, 26, 369],⟨areaIndex (0,1,7),true,(192643/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(192643/1000000)⟩, ⟨areaIndex (0,7,8),true,(587/5000)⟩, ⟨areaIndex (3,7,8),true,(4443/40000)⟩,
   ⟨areaIndex (2,7,8),true,(130539/1000000)⟩, ⟨areaIndex (2,3,8),true,(376843/1000000)⟩, ⟨areaIndex (2,3,4),false,(164319/250000)⟩,
   ⟨areaIndex (2,4,5),false,(675751/1000000)⟩, ⟨areaIndex (2,4,5),true,(85681/250000)⟩, ⟨areaIndex (2,5,7),false,(304489/500000)⟩,
   ⟨areaIndex (2,3,4),true,(324249/1000000)⟩, ⟨areaIndex (0,2,3),true,(45827/125000)⟩, ⟨areaIndex (2,4,8),true,(39181/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[287, 17, 341, 4, 10, 288],⟨areaIndex (0,2,8),true,(153511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 330, 4, 342, 10, 339, 31],⟨areaIndex (3,4,8),true,(5379/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 331, 5, 343, 30, 31],⟨areaIndex (3,5,8),true,(69563/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 332, 6, 344, 343, 17],⟨areaIndex (5,8,9),true,(25137/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[316, 0, 24, 345, 316],⟨areaIndex (2,8,9),false,(686707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 331, 282, 8, 14, 3, 340],⟨areaIndex (3,4,7),true,(4167/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 332, 283, 9, 34, 3, 24],⟨areaIndex (3,5,7),true,(200139/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 336],⟨areaIndex (2,3,5),true,(28437/40000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 374, 363],⟨areaIndex (0,1,3),true,(378643/1000000)⟩⟩, .regular ⟨.polynomial 51,[22, 371, 6],⟨areaIndex (0,3,5),true,(82171/200000)⟩⟩,
   .regular ⟨.polynomial 30,[372, 11, 339],⟨areaIndex (0,5,7),true,(1517/5000)⟩⟩, .regular ⟨.polynomial 33,[23, 354, 5],⟨areaIndex (2,3,4),true,(324257/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(324257/1000000)⟩, ⟨areaIndex (0,5,7),true,(1517/5000)⟩, ⟨areaIndex (0,3,5),true,(82171/200000)⟩,
   ⟨areaIndex (0,1,3),true,(378643/1000000)⟩, ⟨areaIndex (2,3,5),true,(28437/40000)⟩, ⟨areaIndex (3,5,7),true,(200139/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(4167/31250)⟩, ⟨areaIndex (2,8,9),false,(686707/1000000)⟩, ⟨areaIndex (5,8,9),true,(25137/200000)⟩,
   ⟨areaIndex (3,5,8),true,(69563/500000)⟩, ⟨areaIndex (3,4,8),true,(5379/40000)⟩, ⟨areaIndex (0,2,8),true,(153511/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 34,[299, 24, 5],⟨areaIndex (2,5,7),false,(152237/250000)⟩⟩, .regular ⟨.polynomial 0,[300, 354, 10],⟨areaIndex (2,3,8),false,(337437/500000)⟩⟩,
   .regular ⟨.polynomial 35,[355, 17, 343],⟨areaIndex (2,5,7),true,(316539/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 292, 341],⟨areaIndex (2,8,9),true,(372987/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 354, 6, 4, 303],⟨areaIndex (0,3,4),true,(184473/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 352, 362, 355, 22],⟨areaIndex (3,5,9),true,(113749/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[359, 32, 358, 347, 5],⟨areaIndex (5,8,9),true,(125691/1000000)⟩⟩, .regular ⟨.polynomial 13,[307, 374, 4, 10, 8, 379, 338],⟨areaIndex (0,2,7),true,(43937/250000)⟩⟩,
   .regular ⟨.polynomial 15,[349, 365, 346, 12, 1, 32, 6],⟨areaIndex (5,7,9),true,(129019/1000000)⟩⟩, .regular ⟨.polynomial 50,[4, 362, 19, 309, 385, 13, 27],⟨areaIndex (0,3,8),true,(143/800)⟩⟩,
   .regular ⟨.polynomial 43,[267, 355, 362, 377, 380, 15, 339],⟨areaIndex (2,3,7),true,(24479/250000)⟩⟩, .regular ⟨.polynomial 45,[33, 354, 15, 387, 311, 21, 345],⟨areaIndex (2,4,8),true,(78371/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(78371/500000)⟩, ⟨areaIndex (2,3,7),true,(24479/250000)⟩, ⟨areaIndex (0,3,8),true,(143/800)⟩,
   ⟨areaIndex (5,7,9),true,(129019/1000000)⟩, ⟨areaIndex (0,2,7),true,(43937/250000)⟩, ⟨areaIndex (5,8,9),true,(125691/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(113749/1000000)⟩, ⟨areaIndex (0,3,4),true,(184473/1000000)⟩, ⟨areaIndex (2,8,9),true,(372987/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(316539/1000000)⟩, ⟨areaIndex (2,3,8),false,(337437/500000)⟩, ⟨areaIndex (2,5,7),false,(152237/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 20,[4, 390, 1],⟨areaIndex (0,2,3),true,(45833/125000)⟩⟩, .regular ⟨.polynomial 47,[2, 368, 19],⟨areaIndex (2,3,4),true,(16213/50000)⟩⟩,
   .regular ⟨.polynomial 48,[313, 3, 19],⟨areaIndex (2,5,7),false,(121789/200000)⟩⟩, .regular ⟨.polynomial 49,[3, 368, 358],⟨areaIndex (2,4,5),true,(171371/500000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,5),false,(33787/50000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,3,4),false,(328629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[351, 361, 392, 394, 10, 373, 15],⟨areaIndex (2,7,8),true,(130547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[352, 362, 393, 395, 397, 25, 24],⟨areaIndex (3,7,8),true,(111079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[2, 26, 375, 9, 31, 10, 396],⟨areaIndex (0,7,8),true,(117409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[320, 26, 18, 10, 405, 24, 403],⟨areaIndex (0,1,7),true,(12043/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 363, 3, 375, 8, 372, 28],⟨areaIndex (3,4,8),true,(1681/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 364, 4, 376, 27, 28],⟨areaIndex (3,5,8),true,(6957/50000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(6957/50000)⟩, ⟨areaIndex (3,4,8),true,(1681/12500)⟩, ⟨areaIndex (0,1,7),true,(12043/62500)⟩,
   ⟨areaIndex (0,7,8),true,(117409/1000000)⟩, ⟨areaIndex (3,7,8),true,(111079/1000000)⟩, ⟨areaIndex (2,7,8),true,(130547/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(328629/500000)⟩, ⟨areaIndex (2,4,5),false,(33787/50000)⟩, ⟨areaIndex (2,4,5),true,(171371/500000)⟩,
   ⟨areaIndex (2,5,7),false,(121789/200000)⟩, ⟨areaIndex (2,3,4),true,(16213/50000)⟩, ⟨areaIndex (0,2,3),true,(45833/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[9, 365, 5, 377, 376, 15],⟨areaIndex (5,8,9),true,(62847/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[349, 0, 21, 378, 349],⟨areaIndex (2,8,9),false,(343349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 364, 315, 7, 12, 3, 373],⟨areaIndex (3,4,7),true,(133347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 365, 316, 8, 31, 3, 21],⟨areaIndex (3,5,7),true,(4003/20000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 369],⟨areaIndex (2,3,5),true,(710929/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 407, 396],⟨areaIndex (0,1,3),true,(5917/15625)⟩⟩,
   .regular ⟨.polynomial 51,[20, 404, 6],⟨areaIndex (0,3,5),true,(41089/100000)⟩⟩, .regular ⟨.polynomial 30,[405, 10, 372],⟨areaIndex (0,5,7),true,(303409/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 387, 5],⟨areaIndex (2,3,4),true,(324263/1000000)⟩⟩, .regular ⟨.polynomial 34,[332, 22, 5],⟨areaIndex (2,5,7),false,(304467/500000)⟩⟩,
   .regular ⟨.polynomial 0,[333, 387, 10],⟨areaIndex (2,3,8),false,(33743/50000)⟩⟩, .regular ⟨.polynomial 35,[388, 16, 376],⟨areaIndex (2,5,7),true,(316547/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(316547/1000000)⟩, ⟨areaIndex (2,3,8),false,(33743/50000)⟩, ⟨areaIndex (2,5,7),false,(304467/500000)⟩,
   ⟨areaIndex (2,3,4),true,(324263/1000000)⟩, ⟨areaIndex (0,5,7),true,(303409/1000000)⟩, ⟨areaIndex (0,3,5),true,(41089/100000)⟩,
   ⟨areaIndex (0,1,3),true,(5917/15625)⟩, ⟨areaIndex (2,3,5),true,(710929/1000000)⟩, ⟨areaIndex (3,5,7),true,(4003/20000)⟩,
   ⟨areaIndex (3,4,7),true,(133347/1000000)⟩, ⟨areaIndex (2,8,9),false,(343349/500000)⟩, ⟨areaIndex (5,8,9),true,(62847/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 36,[17, 325, 374],⟨areaIndex (2,8,9),true,(74599/200000)⟩⟩, .regular ⟨.polynomial 52,[24, 387, 6, 4, 336],⟨areaIndex (0,3,4),true,(92247/500000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 385, 395, 388, 20],⟨areaIndex (3,5,9),true,(113753/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 380, 392, 11, 5],⟨areaIndex (3,5,8),true,(27829/200000)⟩⟩,
   .regular ⟨.polynomial 9,[393, 31, 392, 381, 6],⟨areaIndex (5,8,9),true,(1964/15625)⟩⟩, .regular ⟨.polynomial 13,[341, 408, 5, 11, 9, 413, 372],⟨areaIndex (0,2,7),true,(87883/500000)⟩⟩,
   .regular ⟨.polynomial 15,[383, 399, 380, 13, 1, 31, 7],⟨areaIndex (5,7,9),true,(129023/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 396, 20, 343, 419, 14, 26],⟨areaIndex (0,3,8),true,(89379/500000)⟩⟩,
   .regular ⟨.polynomial 43,[301, 389, 396, 411, 414, 16, 373],⟨areaIndex (2,3,7),true,(97917/1000000)⟩⟩, .regular ⟨.polynomial 53,[1, 419, 5],⟨areaIndex (0,3,5),true,(410903/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 401, 19],⟨areaIndex (2,3,4),true,(40533/125000)⟩⟩, .regular ⟨.polynomial 48,[346, 2, 19],⟨areaIndex (2,5,7),false,(608933/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(608933/1000000)⟩, ⟨areaIndex (2,3,4),true,(40533/125000)⟩, ⟨areaIndex (0,3,5),true,(410903/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(97917/1000000)⟩, ⟨areaIndex (0,3,8),true,(89379/500000)⟩, ⟨areaIndex (5,7,9),true,(129023/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(87883/500000)⟩, ⟨areaIndex (5,8,9),true,(1964/15625)⟩, ⟨areaIndex (3,5,8),true,(27829/200000)⟩,
   ⟨areaIndex (3,5,9),true,(113753/1000000)⟩, ⟨areaIndex (0,3,4),true,(92247/500000)⟩, ⟨areaIndex (2,8,9),true,(74599/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,5),false,(84467/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[382, 392, 423, 425, 7, 404, 13],⟨areaIndex (2,7,8),true,(2611/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 391, 0, 403, 402, 7],⟨areaIndex (5,8,9),true,(125697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[375, 0, 14, 404, 375],⟨areaIndex (2,8,9),false,(137339/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 390, 341, 2, 23, 12, 13],⟨areaIndex (3,5,7),true,(40031/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(40031/200000)⟩, ⟨areaIndex (2,8,9),false,(137339/200000)⟩, ⟨areaIndex (5,8,9),true,(125697/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(2611/20000)⟩, ⟨areaIndex (2,4,5),false,(84467/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(410903/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,5),false,(84467/125000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,7),true,(40031/200000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(125697/1000000)⟩]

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
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpppmStage1
