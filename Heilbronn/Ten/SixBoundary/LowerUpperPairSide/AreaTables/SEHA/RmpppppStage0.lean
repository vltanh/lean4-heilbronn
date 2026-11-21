module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(623161/1000000)), ((21139/200000),(589857/1000000)), ((556851/1000000),(881577/1000000)), ((461633/1000000),(907/1000)), ((556851/1000000),(881577/1000000)), ((248351/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((160711/500000),(788577/1000000)), ((237291/1000000),(75399/100000)), ((109313/1000000),(546991/1000000)), ((33449/100000),(418893/500000)), ((14359/20000),(1)), ((119863/1000000),(3431/6250))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (1,4,7) true, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(4680237031/6250000000)⟩, ⟨areaIndex (2,5,7),false,(65158608549/100000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(948212857/1000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(581842098949/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(873386934103/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(19291138173/25000000000)⟩, ⟨areaIndex (0,1,3),false,(790585421023/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(126613065897/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(556851/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (4680237031/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (65158608549/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (948212857/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (581842098949/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (873386934103/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (19291138173/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (790585421023/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (126613065897/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (556851/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 4 2 5 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 8 1 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 0 3 5 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 2 3 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 5 0 2 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 0 1 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 1 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 9 0 2 4 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,1,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,5,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,1,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,5,7) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (3,8,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 0 4 1 5 7 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 5 0 1 3 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 5 0 3 4 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 5 0 3 4 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,1,4,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,5,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,5,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,4,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,4,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (1,5,7) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 5 0 4 7 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,4,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .fan (0,2,3) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,3,5) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,3,8) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨2,0,3,5,8⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 7 9 0 2 3 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,2,3,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (0,3,9) 7

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 2 5 0 3 8 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 3 0 7 8 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def terms67 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation68 : Relation := .affine (0,3,4,7)

def clause68 : Clause := [(relation68.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   clause67_holds S hs,
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 27, 18],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[61, 52, 59, 57, 13],⟨areaIndex (0,2,5),true,(50369/500000)⟩⟩,
   .regular ⟨.polynomial 2,[62, 42, 60, 47, 14],⟨areaIndex (1,2,5),true,(1897/20000)⟩⟩, .regular ⟨.polynomial 3,[46, 41, 45, 42, 7],⟨areaIndex (1,3,7),true,(29819/250000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 33, 60, 48, 13],⟨areaIndex (1,2,4),true,(10387/100000)⟩⟩, .regular ⟨.polynomial 5,[61, 33, 3, 36, 7],⟨areaIndex (0,2,7),true,(93429/500000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 39, 50, 40, 6],⟨areaIndex (1,2,3),true,(97969/1000000)⟩⟩, .regular ⟨.polynomial 7,[60, 3, 59, 49, 20],⟨areaIndex (3,5,7),true,(123731/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[66, 40, 59, 5, 12],⟨areaIndex (0,2,5),true,(103229/1000000)⟩⟩, .regular ⟨.polynomial 9,[41, 1, 37, 34, 12],⟨areaIndex (4,5,7),true,(117923/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 25, 37, 0, 11],⟨areaIndex (4,5,8),true,(28971/250000)⟩⟩, .regular ⟨.polynomial 11,[39, 60, 26, 67, 38, 61, 17],⟨areaIndex (2,7,8),true,(111331/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(111331/1000000)⟩, ⟨areaIndex (4,5,8),true,(28971/250000)⟩, ⟨areaIndex (4,5,7),true,(117923/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(103229/1000000)⟩, ⟨areaIndex (3,5,7),true,(123731/1000000)⟩, ⟨areaIndex (1,2,3),true,(97969/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(93429/500000)⟩, ⟨areaIndex (1,2,4),true,(10387/100000)⟩, ⟨areaIndex (1,3,7),true,(29819/250000)⟩,
   ⟨areaIndex (1,2,5),true,(1897/20000)⟩, ⟨areaIndex (0,2,5),true,(50369/500000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 60, 37, 6, 44, 64, 15],⟨areaIndex (0,4,7),true,(60619/500000)⟩⟩, .regular ⟨.polynomial 13,[56, 60, 38, 70, 55, 62, 17],⟨areaIndex (0,3,8),true,(98377/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[67, 53, 62, 57, 66, 54, 26],⟨areaIndex (3,5,7),true,(84947/500000)⟩⟩, .regular ⟨.polynomial 15,[49, 54, 0, 10, 43, 58, 19],⟨areaIndex (2,3,7),true,(139293/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[72, 53, 46, 74, 65, 13, 20],⟨areaIndex (0,2,8),true,(49091/500000)⟩⟩, .regular ⟨.polynomial 17,[76, 45, 56, 8, 4, 14, 19],⟨areaIndex (0,1,7),true,(112231/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 46, 42, 15, 57, 52, 20],⟨areaIndex (1,3,7),true,(64641/500000)⟩⟩, .regular ⟨.polynomial 19,[75, 33, 68, 45, 2, 36, 18],⟨areaIndex (0,7,9),true,(100013/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 72, 1],⟨areaIndex (0,1,3),true,(334513/1000000)⟩⟩, .regular ⟨.polynomial 21,[73, 1, 41],⟨areaIndex (0,3,9),true,(286013/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[71, 69, 11],⟨areaIndex (0,4,5),true,(75471/250000)⟩⟩, .regular ⟨.polynomial 23,[7, 11, 44],⟨areaIndex (2,3,8),true,(42953/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(42953/125000)⟩, ⟨areaIndex (0,4,5),true,(75471/250000)⟩, ⟨areaIndex (0,3,9),true,(286013/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(334513/1000000)⟩, ⟨areaIndex (0,7,9),true,(100013/1000000)⟩, ⟨areaIndex (1,3,7),true,(64641/500000)⟩,
   ⟨areaIndex (0,1,7),true,(112231/1000000)⟩, ⟨areaIndex (0,2,8),true,(49091/500000)⟩, ⟨areaIndex (2,3,7),true,(139293/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(84947/500000)⟩, ⟨areaIndex (0,3,8),true,(98377/1000000)⟩, ⟨areaIndex (0,4,7),true,(60619/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[51, 12, 39],⟨areaIndex (2,5,7),true,(297331/1000000)⟩⟩, .regular ⟨.polynomial 25,[18],⟨areaIndex (1,2,5),true,(97969/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (0,2,5),true,(75471/250000)⟩⟩, .regular ⟨.polynomial 27,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[41, 9, 80, 10, 5, 68, 53],⟨areaIndex (4,5,7),true,(6183/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[41, 68, 16, 11, 7, 70, 51],⟨areaIndex (3,7,9),true,(58131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[37, 0, 10, 82, 79, 53, 46],⟨areaIndex (4,7,8),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[37, 20, 78, 80, 83, 55, 16],⟨areaIndex (3,7,8),true,(12777/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[36, 3, 70, 71, 36],⟨areaIndex (1,5,7),false,(590721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[37, 4, 71, 72, 26, 68, 67],⟨areaIndex (2,3,7),true,(167319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[38, 5, 72, 73, 29, 66],⟨areaIndex (2,4,7),true,(96523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,5, false⟩,[39, 6, 73, 74, 9, 37],⟨areaIndex (2,5,7),false,(284367/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(284367/500000)⟩, ⟨areaIndex (2,4,7),true,(96523/1000000)⟩, ⟨areaIndex (2,3,7),true,(167319/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(590721/1000000)⟩, ⟨areaIndex (3,7,8),true,(12777/125000)⟩, ⟨areaIndex (4,7,8),true,(4599/40000)⟩,
   ⟨areaIndex (3,7,9),true,(58131/500000)⟩, ⟨areaIndex (4,5,7),true,(6183/31250)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(75471/250000)⟩, ⟨areaIndex (1,2,5),true,(97969/1000000)⟩, ⟨areaIndex (2,5,7),true,(297331/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 51, 72, 73, 79, 61, 60],⟨areaIndex (3,4,8),true,(101273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[4, 52, 73, 74, 79, 22],⟨areaIndex (3,5,8),true,(68003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 23, 13, 4, 98, 17, 96],⟨areaIndex (0,1,7),true,(43043/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[11, 1, 66, 15, 74, 41],⟨areaIndex (2,4,8),false,(10107/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[42, 11, 15, 5, 96, 13],⟨areaIndex (0,2,7),true,(220863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[1, 10, 29, 6, 74, 63, 60],⟨areaIndex (3,7,9),true,(24151/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[6, 57, 30, 69, 15, 90],⟨areaIndex (0,5,8),true,(47493/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 58, 31, 70, 77, 28],⟨areaIndex (3,5,8),true,(8829/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[8, 59, 32, 71, 76, 15],⟨areaIndex (4,5,8),true,(145837/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 60],⟨areaIndex (1,4,5),true,(28593/40000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 61],⟨areaIndex (2,3,5),true,(351033/500000)⟩⟩, .regular ⟨.polynomial 30,[16, 62],⟨areaIndex (2,4,5),true,(28593/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(28593/40000)⟩, ⟨areaIndex (2,3,5),true,(351033/500000)⟩, ⟨areaIndex (1,4,5),true,(28593/40000)⟩,
   ⟨areaIndex (4,5,8),true,(145837/1000000)⟩, ⟨areaIndex (3,5,8),true,(8829/62500)⟩, ⟨areaIndex (0,5,8),true,(47493/500000)⟩,
   ⟨areaIndex (3,7,9),true,(24151/200000)⟩, ⟨areaIndex (0,2,7),true,(220863/1000000)⟩, ⟨areaIndex (2,4,8),false,(10107/15625)⟩,
   ⟨areaIndex (0,1,7),true,(43043/250000)⟩, ⟨areaIndex (3,5,8),true,(68003/500000)⟩, ⟨areaIndex (3,4,8),true,(101273/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[9, 100, 29],⟨areaIndex (0,1,3),true,(197227/500000)⟩⟩, .regular ⟨.polynomial 32,[10, 36, 88],⟨areaIndex (0,1,4),true,(38641/100000)⟩⟩,
   .regular ⟨.polynomial 33,[36, 7, 6],⟨areaIndex (0,3,5),true,(334627/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 97, 66],⟨areaIndex (0,5,7),true,(140493/500000)⟩⟩,
   .regular ⟨.polynomial 35,[20, 10, 66],⟨areaIndex (3,8,9),true,(315971/1000000)⟩⟩, .regular ⟨.polynomial 36,[113, 5, 26, 48, 63],⟨areaIndex (1,2,5),true,(110977/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[49, 25, 93, 6, 58],⟨areaIndex (2,4,7),true,(617/6250)⟩⟩, .regular ⟨.polynomial 38,[28, 70, 3, 82, 19],⟨areaIndex (0,5,8),true,(95311/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 11, 10, 83, 58],⟨areaIndex (1,5,8),true,(93767/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 72, 84, 28, 21],⟨areaIndex (4,5,8),true,(74621/500000)⟩⟩,
   .regular ⟨.polynomial 40,[96, 107, 73, 8, 1, 45, 64],⟨areaIndex (1,7,8),true,(94407/1000000)⟩⟩, .regular ⟨.polynomial 11,[34, 108, 74, 115, 86, 46, 65],⟨areaIndex (2,7,8),true,(116913/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(116913/1000000)⟩, ⟨areaIndex (1,7,8),true,(94407/1000000)⟩, ⟨areaIndex (4,5,8),true,(74621/500000)⟩,
   ⟨areaIndex (1,5,8),true,(93767/1000000)⟩, ⟨areaIndex (0,5,8),true,(95311/1000000)⟩, ⟨areaIndex (2,4,7),true,(617/6250)⟩,
   ⟨areaIndex (1,2,5),true,(110977/1000000)⟩, ⟨areaIndex (3,8,9),true,(315971/1000000)⟩, ⟨areaIndex (0,5,7),true,(140493/500000)⟩,
   ⟨areaIndex (0,3,5),true,(334627/1000000)⟩, ⟨areaIndex (0,1,4),true,(38641/100000)⟩, ⟨areaIndex (0,1,3),true,(197227/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[9, 99, 8, 103, 112, 14, 72],⟨areaIndex (3,5,7),true,(179483/1000000)⟩⟩, .regular ⟨.polynomial 41,[12, 36, 42, 34, 113, 7, 33],⟨areaIndex (0,1,7),true,(91859/500000)⟩⟩,
   .regular ⟨.polynomial 42,[116, 37, 86, 35, 114, 14, 34],⟨areaIndex (0,4,7),true,(29151/200000)⟩⟩, .regular ⟨.polynomial 43,[117, 90, 26, 36, 112, 16, 65],⟨areaIndex (0,3,8),true,(122099/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[107, 39, 88, 10, 103, 17, 66],⟨areaIndex (1,3,7),true,(134861/1000000)⟩⟩, .regular ⟨.polynomial 44,[3, 2, 104],⟨areaIndex (0,1,4),true,(422473/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[115, 10, 8],⟨areaIndex (0,4,5),true,(337553/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 113, 82],⟨areaIndex (0,5,7),true,(281311/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 9, 83],⟨areaIndex (1,5,7),true,(140587/500000)⟩⟩, .regular ⟨.polynomial 47,[71, 96, 11],⟨areaIndex (2,4,8),false,(127867/200000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 10, 39],⟨areaIndex (2,4,8),true,(20663/62500)⟩⟩, .regular ⟨.polynomial 24,[98, 11, 86],⟨areaIndex (2,5,7),true,(302913/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(302913/1000000)⟩, ⟨areaIndex (2,4,8),true,(20663/62500)⟩, ⟨areaIndex (2,4,8),false,(127867/200000)⟩,
   ⟨areaIndex (1,5,7),true,(140587/500000)⟩, ⟨areaIndex (0,5,7),true,(281311/1000000)⟩, ⟨areaIndex (0,4,5),true,(337553/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(422473/1000000)⟩, ⟨areaIndex (1,3,7),true,(134861/1000000)⟩, ⟨areaIndex (0,3,8),true,(122099/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(29151/200000)⟩, ⟨areaIndex (0,1,7),true,(91859/500000)⟩, ⟨areaIndex (3,5,7),true,(179483/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 26,[5],⟨areaIndex (0,2,5),true,(337553/1000000)⟩⟩, .regular ⟨.polynomial 49,[25],⟨areaIndex (2,3,4),false,(11407/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[87, 9, 126, 12, 7, 28, 99],⟨areaIndex (4,5,7),true,(25983/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[87, 114, 12, 13, 2, 21, 77],⟨areaIndex (2,5,7),false,(136791/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[87, 42, 128, 35, 125, 5, 39],⟨areaIndex (4,7,8),true,(120393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[83, 19, 21, 126, 129, 101, 16],⟨areaIndex (3,7,8),true,(20673/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[82, 3, 9, 117, 82],⟨areaIndex (1,5,7),false,(580713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[83, 4, 10, 118, 74, 31],⟨areaIndex (2,4,7),true,(999/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[1, 95, 21, 23, 123, 105, 104],⟨areaIndex (3,4,8),true,(12677/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[83, 6, 9, 1, 141, 15, 139],⟨areaIndex (0,1,7),true,(3222/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[84, 24, 109, 11, 28, 36],⟨areaIndex (1,5,8),true,(23549/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[13, 6, 23, 3, 116, 105, 30],⟨areaIndex (3,7,9),true,(799/6250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(799/6250)⟩, ⟨areaIndex (1,5,8),true,(23549/250000)⟩, ⟨areaIndex (0,1,7),true,(3222/15625)⟩,
   ⟨areaIndex (3,4,8),true,(12677/125000)⟩, ⟨areaIndex (2,4,7),true,(999/10000)⟩, ⟨areaIndex (1,5,7),false,(580713/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(20673/200000)⟩, ⟨areaIndex (4,7,8),true,(120393/1000000)⟩, ⟨areaIndex (2,5,7),false,(136791/250000)⟩,
   ⟨areaIndex (4,5,7),true,(25983/125000)⟩, ⟨areaIndex (2,3,4),false,(11407/40000)⟩, ⟨areaIndex (0,2,5),true,(337553/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[8, 99, 24, 111, 11, 16],⟨areaIndex (0,5,8),true,(52593/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 100, 25, 112, 38, 24],⟨areaIndex (3,5,8),true,(74917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[10, 101, 26, 113, 38, 11],⟨areaIndex (4,5,8),true,(78413/500000)⟩⟩, .regular ⟨.polynomial 28,[10, 102],⟨areaIndex (1,4,5),true,(720243/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 103],⟨areaIndex (2,3,5),true,(140643/200000)⟩⟩, .regular ⟨.polynomial 30,[12, 104],⟨areaIndex (2,4,5),true,(720243/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 27, 129],⟨areaIndex (0,1,4),true,(444963/1000000)⟩⟩, .regular ⟨.polynomial 33,[27, 6, 5],⟨areaIndex (0,3,5),true,(377119/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 138, 107],⟨areaIndex (0,5,7),true,(145593/500000)⟩⟩, .regular ⟨.polynomial 50,[10, 34, 108],⟨areaIndex (1,5,7),true,(281603/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 10, 108],⟨areaIndex (3,8,9),true,(64841/200000)⟩⟩, .regular ⟨.polynomial 36,[155, 5, 22, 90, 105],⟨areaIndex (1,2,5),true,(115751/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(115751/1000000)⟩, ⟨areaIndex (3,8,9),true,(64841/200000)⟩, ⟨areaIndex (1,5,7),true,(281603/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(145593/500000)⟩, ⟨areaIndex (0,3,5),true,(377119/1000000)⟩, ⟨areaIndex (0,1,4),true,(444963/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(720243/1000000)⟩, ⟨areaIndex (2,3,5),true,(140643/200000)⟩, ⟨areaIndex (1,4,5),true,(720243/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(78413/500000)⟩, ⟨areaIndex (3,5,8),true,(74917/500000)⟩, ⟨areaIndex (0,5,8),true,(52593/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 51,[23, 125, 151, 6, 106],⟨areaIndex (2,5,9),true,(111589/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 130, 141, 8, 97],⟨areaIndex (1,2,3),true,(101709/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[93, 23, 137, 8, 102],⟨areaIndex (2,4,7),true,(100471/1000000)⟩⟩, .regular ⟨.polynomial 52,[9, 121, 128, 124, 25],⟨areaIndex (4,5,9),true,(265211/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[27, 115, 7, 127, 24],⟨areaIndex (0,5,8),true,(21373/200000)⟩⟩, .regular ⟨.polynomial 39,[5, 14, 13, 128, 103],⟨areaIndex (1,5,8),true,(96571/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 117, 129, 27, 26],⟨areaIndex (4,5,8),true,(157747/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 152, 118, 12, 1, 40, 109],⟨areaIndex (1,7,8),true,(52613/500000)⟩⟩,
   .regular ⟨.polynomial 11,[32, 153, 119, 160, 131, 41, 110],⟨areaIndex (2,7,8),true,(3013/25000)⟩⟩, .regular ⟨.polynomial 14,[13, 144, 12, 148, 157, 17, 117],⟨areaIndex (3,5,7),true,(187181/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 34, 145, 33, 43, 10, 108],⟨areaIndex (0,1,7),true,(207637/1000000)⟩⟩, .regular ⟨.polynomial 42,[161, 35, 131, 34, 159, 17, 79],⟨areaIndex (0,4,7),true,(150747/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(150747/1000000)⟩, ⟨areaIndex (0,1,7),true,(207637/1000000)⟩, ⟨areaIndex (3,5,7),true,(187181/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(3013/25000)⟩, ⟨areaIndex (1,7,8),true,(52613/500000)⟩, ⟨areaIndex (4,5,8),true,(157747/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(96571/1000000)⟩, ⟨areaIndex (0,5,8),true,(21373/200000)⟩, ⟨areaIndex (4,5,9),true,(265211/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(100471/1000000)⟩, ⟨areaIndex (1,2,3),true,(101709/1000000)⟩, ⟨areaIndex (2,5,9),true,(111589/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 43,[162, 135, 27, 35, 157, 19, 110],⟨areaIndex (0,3,8),true,(31593/250000)⟩⟩, .regular ⟨.polynomial 53,[1, 136, 32, 36, 158, 37, 111],⟨areaIndex (0,7,8),true,(18791/200000)⟩⟩,
   .regular ⟨.polynomial 18,[153, 38, 134, 14, 149, 21, 112],⟨areaIndex (1,3,7),true,(136407/1000000)⟩⟩, .regular ⟨.polynomial 44,[4, 3, 150],⟨areaIndex (0,1,4),true,(56423/125000)⟩⟩,
   .regular ⟨.polynomial 22,[161, 11, 9],⟨areaIndex (0,4,5),true,(89403/250000)⟩⟩, .regular ⟨.polynomial 45,[12, 3, 128],⟨areaIndex (0,5,7),true,(14691/50000)⟩⟩,
   .regular ⟨.polynomial 54,[153, 10, 37],⟨areaIndex (1,4,8),true,(318619/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 11, 130],⟨areaIndex (1,5,7),true,(294797/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[118, 143, 13],⟨areaIndex (2,4,8),false,(63083/100000)⟩⟩, .regular ⟨.polynomial 48,[18, 12, 40],⟨areaIndex (2,4,8),true,(42673/125000)⟩⟩,
   .regular ⟨.polynomial 24,[145, 13, 133],⟨areaIndex (2,5,7),true,(7663/25000)⟩⟩, .regular ⟨.polynomial 55,[19],⟨areaIndex (2,5,9),false,(734789/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(734789/1000000)⟩, ⟨areaIndex (2,5,7),true,(7663/25000)⟩, ⟨areaIndex (2,4,8),true,(42673/125000)⟩,
   ⟨areaIndex (2,4,8),false,(63083/100000)⟩, ⟨areaIndex (1,5,7),true,(294797/1000000)⟩, ⟨areaIndex (1,4,8),true,(318619/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(14691/50000)⟩, ⟨areaIndex (0,4,5),true,(89403/250000)⟩, ⟨areaIndex (0,1,4),true,(56423/125000)⟩,
   ⟨areaIndex (1,3,7),true,(136407/1000000)⟩, ⟨areaIndex (0,7,8),true,(18791/200000)⟩, ⟨areaIndex (0,3,8),true,(31593/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 26,[7],⟨areaIndex (0,2,5),true,(89403/250000)⟩⟩, .regular ⟨.polynomial 49,[31],⟨areaIndex (2,3,4),false,(279757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[135, 11, 174, 15, 9, 34, 147],⟨areaIndex (4,5,7),true,(212441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[136, 12, 175, 16, 172, 8, 42],⟨areaIndex (4,7,8),true,(487/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[136, 163, 16, 17, 3, 28, 126],⟨areaIndex (2,5,7),false,(537393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[131, 22, 24, 174, 177, 149, 19],⟨areaIndex (3,7,8),true,(3259/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[131, 20, 10, 15, 170, 159, 29],⟨areaIndex (2,7,9),true,(2389/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[131, 4, 11, 166, 131],⟨areaIndex (1,5,7),false,(72017/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[132, 5, 12, 167, 30, 163, 39],⟨areaIndex (2,3,7),true,(2668/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[133, 6, 13, 168, 124, 39],⟨areaIndex (2,4,7),true,(10101/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 145, 26, 28, 173, 155, 154],⟨areaIndex (3,4,8),true,(101483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[133, 8, 12, 1, 191, 19, 189],⟨areaIndex (0,1,7),true,(27201/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(27201/125000)⟩, ⟨areaIndex (3,4,8),true,(101483/1000000)⟩, ⟨areaIndex (2,4,7),true,(10101/100000)⟩,
   ⟨areaIndex (2,3,7),true,(2668/15625)⟩, ⟨areaIndex (1,5,7),false,(72017/125000)⟩, ⟨areaIndex (2,7,9),true,(2389/25000)⟩,
   ⟨areaIndex (3,7,8),true,(3259/31250)⟩, ⟨areaIndex (2,5,7),false,(537393/1000000)⟩, ⟨areaIndex (4,7,8),true,(487/4000)⟩,
   ⟨areaIndex (4,5,7),true,(212441/1000000)⟩, ⟨areaIndex (2,3,4),false,(279757/1000000)⟩, ⟨areaIndex (0,2,5),true,(89403/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[134, 9, 13, 2, 188, 11],⟨areaIndex (0,2,7),true,(234589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[135, 30, 160, 15, 37, 45],⟨areaIndex (1,5,8),true,(24173/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[17, 10, 29, 4, 167, 156, 39],⟨areaIndex (3,7,9),true,(130021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[10, 150, 30, 162, 14, 21],⟨areaIndex (0,5,8),true,(22547/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 151, 31, 163, 47, 30],⟨areaIndex (3,5,8),true,(154089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[12, 152, 32, 164, 47, 14],⟨areaIndex (4,5,8),true,(2522/15625)⟩⟩,
   .regular ⟨.polynomial 28,[14, 153],⟨areaIndex (1,4,5),true,(451/625)⟩⟩, .regular ⟨.polynomial 29,[13, 154],⟨areaIndex (2,3,5),true,(352069/500000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 155],⟨areaIndex (2,4,5),true,(451/625)⟩⟩, .regular ⟨.polynomial 32,[9, 33, 180],⟨areaIndex (0,1,4),true,(92271/200000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 194, 13],⟨areaIndex (0,2,3),true,(498341/1000000)⟩⟩, .regular ⟨.polynomial 33,[34, 7, 6],⟨areaIndex (0,3,5),true,(98299/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(98299/250000)⟩, ⟨areaIndex (0,2,3),true,(498341/1000000)⟩, ⟨areaIndex (0,1,4),true,(92271/200000)⟩,
   ⟨areaIndex (2,4,5),true,(451/625)⟩, ⟨areaIndex (2,3,5),true,(352069/500000)⟩, ⟨areaIndex (1,4,5),true,(451/625)⟩,
   ⟨areaIndex (4,5,8),true,(2522/15625)⟩, ⟨areaIndex (3,5,8),true,(154089/1000000)⟩, ⟨areaIndex (0,5,8),true,(22547/200000)⟩,
   ⟨areaIndex (3,7,9),true,(130021/1000000)⟩, ⟨areaIndex (1,5,8),true,(24173/250000)⟩, ⟨areaIndex (0,2,7),true,(234589/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 34,[8, 34, 159],⟨areaIndex (0,5,7),true,(29969/100000)⟩⟩, .regular ⟨.polynomial 50,[11, 41, 160],⟨areaIndex (1,5,7),true,(147459/500000)⟩⟩,
   .regular ⟨.polynomial 57,[118, 173, 9],⟨areaIndex (2,3,8),false,(659911/1000000)⟩⟩, .regular ⟨.polynomial 58,[18, 42, 21],⟨areaIndex (2,3,8),true,(9889/25000)⟩⟩,
   .regular ⟨.polynomial 35,[22, 13, 162],⟨areaIndex (3,8,9),true,(327309/1000000)⟩⟩, .regular ⟨.polynomial 36,[209, 8, 28, 144, 159],⟨areaIndex (1,2,5),true,(59129/500000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 31, 29, 21, 122],⟨areaIndex (0,2,7),true,(117869/500000)⟩⟩, .regular ⟨.polynomial 60,[8, 178, 30, 3, 123],⟨areaIndex (0,2,8),true,(207059/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 185, 196, 12, 32],⟨areaIndex (1,2,3),true,(13011/125000)⟩⟩, .regular ⟨.polynomial 61,[3, 182, 197, 12, 33],⟨areaIndex (1,2,4),true,(53149/500000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 31, 193, 13, 158],⟨areaIndex (2,4,7),true,(101739/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 177, 184, 180, 33],⟨areaIndex (4,5,9),true,(135399/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(135399/500000)⟩, ⟨areaIndex (2,4,7),true,(101739/1000000)⟩, ⟨areaIndex (1,2,4),true,(53149/500000)⟩,
   ⟨areaIndex (1,2,3),true,(13011/125000)⟩, ⟨areaIndex (0,2,8),true,(207059/1000000)⟩, ⟨areaIndex (0,2,7),true,(117869/500000)⟩,
   ⟨areaIndex (1,2,5),true,(59129/500000)⟩, ⟨areaIndex (3,8,9),true,(327309/1000000)⟩, ⟨areaIndex (2,3,8),true,(9889/25000)⟩,
   ⟨areaIndex (2,3,8),false,(659911/1000000)⟩, ⟨areaIndex (1,5,7),true,(147459/500000)⟩, ⟨areaIndex (0,5,7),true,(29969/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 38,[35, 171, 11, 183, 31],⟨areaIndex (0,5,8),true,(113751/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 19, 18, 184, 159],⟨areaIndex (1,5,8),true,(3911/40000)⟩⟩,
   .regular ⟨.polynomial 10,[17, 173, 185, 35, 33],⟨areaIndex (4,5,8),true,(80821/500000)⟩⟩, .regular ⟨.polynomial 40,[13, 208, 174, 17, 1, 51, 165],⟨areaIndex (1,7,8),true,(54821/500000)⟩⟩,
   .regular ⟨.polynomial 11,[41, 209, 175, 216, 187, 52, 166],⟨areaIndex (2,7,8),true,(121551/1000000)⟩⟩, .regular ⟨.polynomial 14,[17, 200, 16, 204, 213, 22, 173],⟨areaIndex (3,5,7),true,(95443/500000)⟩⟩,
   .regular ⟨.polynomial 17,[20, 43, 201, 41, 54, 12, 164],⟨areaIndex (0,1,7),true,(109179/500000)⟩⟩, .regular ⟨.polynomial 42,[217, 44, 187, 42, 215, 22, 135],⟨areaIndex (0,4,7),true,(76723/500000)⟩⟩,
   .regular ⟨.polynomial 43,[218, 191, 33, 43, 213, 24, 166],⟨areaIndex (0,3,8),true,(32201/250000)⟩⟩, .regular ⟨.polynomial 53,[1, 192, 41, 44, 214, 46, 167],⟨areaIndex (0,7,8),true,(97911/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[209, 47, 190, 16, 205, 26, 168],⟨areaIndex (1,3,7),true,(34341/250000)⟩⟩, .regular ⟨.polynomial 62,[24, 181, 2, 40, 15, 32, 20],⟨areaIndex (0,7,9),true,(64839/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(64839/500000)⟩, ⟨areaIndex (1,3,7),true,(34341/250000)⟩, ⟨areaIndex (0,7,8),true,(97911/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(32201/250000)⟩, ⟨areaIndex (0,4,7),true,(76723/500000)⟩, ⟨areaIndex (0,1,7),true,(109179/500000)⟩,
   ⟨areaIndex (3,5,7),true,(95443/500000)⟩, ⟨areaIndex (2,7,8),true,(121551/1000000)⟩, ⟨areaIndex (1,7,8),true,(54821/500000)⟩,
   ⟨areaIndex (4,5,8),true,(80821/500000)⟩, ⟨areaIndex (1,5,8),true,(3911/40000)⟩, ⟨areaIndex (0,5,8),true,(113751/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 44,[5, 4, 207],⟨areaIndex (0,1,4),true,(116201/250000)⟩⟩, .regular ⟨.polynomial 63,[18, 221, 40],⟨areaIndex (0,2,3),true,(49949/100000)⟩⟩,
   .regular ⟨.polynomial 22,[219, 13, 11],⟨areaIndex (0,4,5),true,(368393/1000000)⟩⟩, .regular ⟨.polynomial 45,[14, 5, 186],⟨areaIndex (0,5,7),true,(152331/500000)⟩⟩,
   .regular ⟨.polynomial 54,[211, 12, 48],⟨areaIndex (1,4,8),true,(40549/125000)⟩⟩, .regular ⟨.polynomial 46,[15, 13, 188],⟨areaIndex (1,5,7),true,(300417/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[176, 201, 15],⟨areaIndex (2,4,8),false,(125387/200000)⟩⟩, .regular ⟨.polynomial 48,[20, 14, 51],⟨areaIndex (2,4,8),true,(4313/12500)⟩⟩,
   .regular ⟨.polynomial 24,[203, 15, 191],⟨areaIndex (2,5,7),true,(307551/1000000)⟩⟩, .regular ⟨.polynomial 55,[21],⟨areaIndex (2,5,9),false,(364601/500000)⟩⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (0,2,5),true,(368393/1000000)⟩⟩, .regular ⟨.polynomial 49,[38],⟨areaIndex (2,3,4),false,(174/625)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(174/625)⟩, ⟨areaIndex (0,2,5),true,(368393/1000000)⟩, ⟨areaIndex (2,5,9),false,(364601/500000)⟩,
   ⟨areaIndex (2,5,7),true,(307551/1000000)⟩, ⟨areaIndex (2,4,8),true,(4313/12500)⟩, ⟨areaIndex (2,4,8),false,(125387/200000)⟩,
   ⟨areaIndex (1,5,7),true,(300417/1000000)⟩, ⟨areaIndex (1,4,8),true,(40549/125000)⟩, ⟨areaIndex (0,5,7),true,(152331/500000)⟩,
   ⟨areaIndex (0,4,5),true,(368393/1000000)⟩, ⟨areaIndex (0,2,3),true,(49949/100000)⟩, ⟨areaIndex (0,1,4),true,(116201/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[193, 13, 232, 17, 9, 41, 205],⟨areaIndex (4,5,7),true,(107397/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[194, 14, 233, 18, 230, 8, 50],⟨areaIndex (4,7,8),true,(61281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[194, 221, 18, 19, 3, 32, 184],⟨areaIndex (2,5,7),false,(266053/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[189, 24, 26, 232, 235, 207, 21],⟨areaIndex (3,7,8),true,(26183/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[188, 3, 10, 223, 188],⟨areaIndex (1,5,7),false,(573783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[189, 4, 11, 224, 32, 220, 45],⟨areaIndex (2,3,7),true,(172273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[190, 5, 12, 225, 32, 45],⟨areaIndex (2,4,7),true,(51011/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 202, 27, 29, 230, 212, 211],⟨areaIndex (3,4,8),true,(101517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[160, 26, 11, 2, 18, 9],⟨areaIndex (0,2,7),true,(239341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[191, 8, 12, 2, 249, 20, 247],⟨areaIndex (0,1,7),true,(222709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[192, 31, 217, 14, 40, 51],⟨areaIndex (1,5,8),true,(48903/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[16, 9, 30, 4, 224, 213, 42],⟨areaIndex (3,7,9),true,(131129/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(131129/1000000)⟩, ⟨areaIndex (1,5,8),true,(48903/500000)⟩, ⟨areaIndex (0,1,7),true,(222709/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(239341/1000000)⟩, ⟨areaIndex (3,4,8),true,(101517/1000000)⟩, ⟨areaIndex (2,4,7),true,(51011/500000)⟩,
   ⟨areaIndex (2,3,7),true,(172273/1000000)⟩, ⟨areaIndex (1,5,7),false,(573783/1000000)⟩, ⟨areaIndex (3,7,8),true,(26183/250000)⟩,
   ⟨areaIndex (2,5,7),false,(266053/500000)⟩, ⟨areaIndex (4,7,8),true,(61281/500000)⟩, ⟨areaIndex (4,5,7),true,(107397/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[9, 207, 31, 219, 13, 20],⟨areaIndex (0,5,8),true,(58817/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 208, 32, 220, 53, 31],⟨areaIndex (3,5,8),true,(156429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[11, 209, 33, 221, 53, 13],⟨areaIndex (4,5,8),true,(8183/50000)⟩⟩, .regular ⟨.polynomial 28,[13, 210],⟨areaIndex (1,4,5),true,(180603/250000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 211],⟨areaIndex (2,3,5),true,(352291/500000)⟩⟩, .regular ⟨.polynomial 30,[15, 212],⟨areaIndex (2,4,5),true,(180603/250000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 34, 237],⟨areaIndex (0,1,4),true,(93831/200000)⟩⟩, .regular ⟨.polynomial 56,[10, 251, 13],⟨areaIndex (0,2,3),true,(252307/500000)⟩⟩,
   .regular ⟨.polynomial 33,[35, 7, 6],⟨areaIndex (0,3,5),true,(402867/1000000)⟩⟩, .regular ⟨.polynomial 64,[253, 33, 9],⟨areaIndex (0,3,9),true,(353807/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 36, 217],⟨areaIndex (0,5,7),true,(61709/200000)⟩⟩, .regular ⟨.polynomial 50,[12, 43, 218],⟨areaIndex (1,5,7),true,(9389/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(9389/31250)⟩, ⟨areaIndex (0,5,7),true,(61709/200000)⟩, ⟨areaIndex (0,3,9),true,(353807/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(402867/1000000)⟩, ⟨areaIndex (0,2,3),true,(252307/500000)⟩, ⟨areaIndex (0,1,4),true,(93831/200000)⟩,
   ⟨areaIndex (2,4,5),true,(180603/250000)⟩, ⟨areaIndex (2,3,5),true,(352291/500000)⟩, ⟨areaIndex (1,4,5),true,(180603/250000)⟩,
   ⟨areaIndex (4,5,8),true,(8183/50000)⟩, ⟨areaIndex (3,5,8),true,(156429/1000000)⟩, ⟨areaIndex (0,5,8),true,(58817/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 35,[20, 12, 218],⟨areaIndex (3,8,9),true,(328861/1000000)⟩⟩, .regular ⟨.polynomial 36,[265, 7, 26, 51, 215],⟨areaIndex (1,2,5),true,(120629/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[6, 29, 27, 20, 178],⟨areaIndex (0,2,7),true,(241079/1000000)⟩⟩, .regular ⟨.polynomial 51,[28, 236, 262, 9, 217],⟨areaIndex (2,5,9),true,(1798/15625)⟩⟩,
   .regular ⟨.polynomial 6,[2, 241, 252, 11, 30],⟨areaIndex (1,2,3),true,(26311/250000)⟩⟩, .regular ⟨.polynomial 61,[3, 238, 253, 11, 31],⟨areaIndex (1,2,4),true,(53759/500000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 29, 249, 12, 214],⟨areaIndex (2,4,7),true,(20481/200000)⟩⟩, .regular ⟨.polynomial 52,[13, 233, 240, 236, 31],⟨areaIndex (4,5,9),true,(272389/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[33, 227, 9, 239, 29],⟨areaIndex (0,5,8),true,(118313/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 18, 17, 240, 215],⟨areaIndex (1,5,8),true,(98603/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 229, 241, 33, 31],⟨areaIndex (4,5,8),true,(81901/500000)⟩⟩, .regular ⟨.polynomial 40,[11, 264, 230, 16, 1, 51, 221],⟨areaIndex (1,7,8),true,(1746/15625)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(1746/15625)⟩, ⟨areaIndex (4,5,8),true,(81901/500000)⟩, ⟨areaIndex (1,5,8),true,(98603/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(118313/1000000)⟩, ⟨areaIndex (4,5,9),true,(272389/1000000)⟩, ⟨areaIndex (2,4,7),true,(20481/200000)⟩,
   ⟨areaIndex (1,2,4),true,(53759/500000)⟩, ⟨areaIndex (1,2,3),true,(26311/250000)⟩, ⟨areaIndex (2,5,9),true,(1798/15625)⟩,
   ⟨areaIndex (0,2,7),true,(241079/1000000)⟩, ⟨areaIndex (1,2,5),true,(120629/1000000)⟩, ⟨areaIndex (3,8,9),true,(328861/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 11,[39, 265, 231, 272, 243, 52, 222],⟨areaIndex (2,7,8),true,(60999/500000)⟩⟩, .regular ⟨.polynomial 14,[16, 256, 14, 260, 269, 21, 229],⟨areaIndex (3,5,7),true,(9691/50000)⟩⟩,
   .regular ⟨.polynomial 17,[19, 41, 257, 39, 54, 12, 220],⟨areaIndex (0,1,7),true,(22353/100000)⟩⟩, .regular ⟨.polynomial 42,[273, 42, 243, 40, 271, 21, 191],⟨areaIndex (0,4,7),true,(154779/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[274, 247, 32, 41, 269, 23, 222],⟨areaIndex (0,3,8),true,(65053/500000)⟩⟩, .regular ⟨.polynomial 65,[0, 13, 16, 42, 19, 248, 193],⟨areaIndex (0,8,9),true,(46589/250000)⟩⟩,
   .regular ⟨.polynomial 53,[2, 249, 40, 43, 271, 45, 224],⟨areaIndex (0,7,8),true,(24997/250000)⟩⟩, .regular ⟨.polynomial 18,[266, 46, 247, 17, 262, 26, 225],⟨areaIndex (1,3,7),true,(17229/125000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 4, 263],⟨areaIndex (0,1,4),true,(471309/1000000)⟩⟩, .regular ⟨.polynomial 63,[18, 277, 39],⟨areaIndex (0,2,3),true,(31647/62500)⟩⟩,
   .regular ⟨.polynomial 22,[275, 13, 11],⟨areaIndex (0,4,5),true,(75023/200000)⟩⟩, .regular ⟨.polynomial 45,[14, 4, 242],⟨areaIndex (0,5,7),true,(311301/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(311301/1000000)⟩, ⟨areaIndex (0,4,5),true,(75023/200000)⟩, ⟨areaIndex (0,2,3),true,(31647/62500)⟩,
   ⟨areaIndex (0,1,4),true,(471309/1000000)⟩, ⟨areaIndex (1,3,7),true,(17229/125000)⟩, ⟨areaIndex (0,7,8),true,(24997/250000)⟩,
   ⟨areaIndex (0,8,9),true,(46589/250000)⟩, ⟨areaIndex (0,3,8),true,(65053/500000)⟩, ⟨areaIndex (0,4,7),true,(154779/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(22353/100000)⟩, ⟨areaIndex (3,5,7),true,(9691/50000)⟩, ⟨areaIndex (2,7,8),true,(60999/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 54,[267, 12, 46],⟨areaIndex (1,4,8),true,(163653/500000)⟩⟩, .regular ⟨.polynomial 46,[15, 13, 244],⟨areaIndex (1,5,7),true,(303347/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[232, 257, 15],⟨areaIndex (2,4,8),false,(24991/40000)⟩⟩, .regular ⟨.polynomial 48,[20, 14, 49],⟨areaIndex (2,4,8),true,(69393/200000)⟩⟩,
   .regular ⟨.polynomial 24,[259, 15, 247],⟨areaIndex (2,5,7),true,(153999/500000)⟩⟩, .regular ⟨.polynomial 55,[21],⟨areaIndex (2,5,9),false,(727611/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (0,2,5),true,(75023/200000)⟩⟩, .regular ⟨.polynomial 49,[37],⟨areaIndex (2,3,4),false,(69397/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[249, 12, 288, 17, 9, 40, 261],⟨areaIndex (4,5,7),true,(6757/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[250, 13, 289, 18, 286, 8, 49],⟨areaIndex (4,7,8),true,(12297/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[250, 277, 18, 19, 3, 32, 240],⟨areaIndex (2,5,7),false,(529093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[245, 24, 26, 288, 291, 263, 21],⟨areaIndex (3,7,8),true,(26271/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(26271/250000)⟩, ⟨areaIndex (2,5,7),false,(529093/1000000)⟩, ⟨areaIndex (4,7,8),true,(12297/100000)⟩,
   ⟨areaIndex (4,5,7),true,(6757/31250)⟩, ⟨areaIndex (2,3,4),false,(69397/250000)⟩, ⟨areaIndex (0,2,5),true,(75023/200000)⟩,
   ⟨areaIndex (2,5,9),false,(727611/1000000)⟩, ⟨areaIndex (2,5,7),true,(153999/500000)⟩, ⟨areaIndex (2,4,8),true,(69393/200000)⟩,
   ⟨areaIndex (2,4,8),false,(24991/40000)⟩, ⟨areaIndex (1,5,7),true,(303347/1000000)⟩, ⟨areaIndex (1,4,8),true,(163653/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[244, 3, 10, 279, 244],⟨areaIndex (1,5,7),false,(572353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[245, 4, 11, 280, 32, 276, 44],⟨areaIndex (2,3,7),true,(43251/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[246, 5, 12, 281, 32, 44],⟨areaIndex (2,4,7),true,(5129/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 258, 27, 29, 286, 268, 267],⟨areaIndex (3,4,8),true,(101539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[216, 26, 11, 2, 18, 9],⟨areaIndex (0,2,7),true,(243497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[247, 8, 12, 2, 305, 20, 303],⟨areaIndex (0,1,7),true,(22517/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[248, 31, 273, 14, 40, 50],⟨areaIndex (1,5,8),true,(49311/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[16, 9, 30, 4, 280, 269, 42],⟨areaIndex (3,7,9),true,(5269/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[9, 263, 31, 275, 13, 20],⟨areaIndex (0,5,8),true,(120653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 264, 32, 276, 52, 31],⟨areaIndex (3,5,8),true,(78957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[11, 265, 33, 277, 52, 13],⟨areaIndex (4,5,8),true,(82493/500000)⟩⟩, .regular ⟨.polynomial 28,[13, 266],⟨areaIndex (1,4,5),true,(36141/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(36141/50000)⟩, ⟨areaIndex (4,5,8),true,(82493/500000)⟩, ⟨areaIndex (3,5,8),true,(78957/500000)⟩,
   ⟨areaIndex (0,5,8),true,(120653/1000000)⟩, ⟨areaIndex (3,7,9),true,(5269/40000)⟩, ⟨areaIndex (1,5,8),true,(49311/500000)⟩,
   ⟨areaIndex (0,1,7),true,(22517/100000)⟩, ⟨areaIndex (0,2,7),true,(243497/1000000)⟩, ⟨areaIndex (3,4,8),true,(101539/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(5129/50000)⟩, ⟨areaIndex (2,3,7),true,(43251/250000)⟩, ⟨areaIndex (1,5,7),false,(572353/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 29,[12, 267],⟨areaIndex (2,3,5),true,(352467/500000)⟩⟩, .regular ⟨.polynomial 30,[15, 268],⟨areaIndex (2,4,5),true,(36141/50000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 34, 293],⟨areaIndex (0,1,4),true,(472949/1000000)⟩⟩, .regular ⟨.polynomial 56,[10, 307, 13],⟨areaIndex (0,2,3),true,(509501/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[35, 7, 6],⟨areaIndex (0,3,5),true,(408673/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 34, 272],⟨areaIndex (0,5,7),true,(313641/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 42, 273],⟨areaIndex (1,5,7),true,(151683/500000)⟩⟩, .regular ⟨.polynomial 57,[231, 286, 9],⟨areaIndex (2,3,8),false,(328043/500000)⟩⟩,
   .regular ⟨.polynomial 35,[20, 12, 274],⟨areaIndex (3,8,9),true,(329809/1000000)⟩⟩, .regular ⟨.polynomial 36,[321, 7, 26, 51, 271],⟨areaIndex (1,2,5),true,(122001/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[6, 29, 27, 20, 234],⟨areaIndex (0,2,7),true,(122283/500000)⟩⟩, .regular ⟨.polynomial 6,[1, 296, 307, 10, 29],⟨areaIndex (1,2,3),true,(21139/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(21139/200000)⟩, ⟨areaIndex (0,2,7),true,(122283/500000)⟩, ⟨areaIndex (1,2,5),true,(122001/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(329809/1000000)⟩, ⟨areaIndex (2,3,8),false,(328043/500000)⟩, ⟨areaIndex (1,5,7),true,(151683/500000)⟩,
   ⟨areaIndex (0,5,7),true,(313641/1000000)⟩, ⟨areaIndex (0,3,5),true,(408673/1000000)⟩, ⟨areaIndex (0,2,3),true,(509501/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(472949/1000000)⟩, ⟨areaIndex (2,4,5),true,(36141/50000)⟩, ⟨areaIndex (2,3,5),true,(352467/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 61,[2, 293, 308, 10, 30],⟨areaIndex (1,2,4),true,(107981/1000000)⟩⟩, .regular ⟨.polynomial 37,[0, 28, 304, 11, 269],⟨areaIndex (2,4,7),true,(6421/62500)⟩⟩,
   .regular ⟨.polynomial 52,[12, 288, 295, 291, 30],⟨areaIndex (4,5,9),true,(273323/1000000)⟩⟩, .regular ⟨.polynomial 38,[32, 282, 9, 294, 28],⟨areaIndex (0,5,8),true,(15133/125000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 17, 16, 295, 270],⟨areaIndex (1,5,8),true,(24771/250000)⟩⟩, .regular ⟨.polynomial 10,[15, 284, 296, 32, 30],⟨areaIndex (4,5,8),true,(82529/500000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 319, 285, 15, 1, 50, 276],⟨areaIndex (1,7,8),true,(56407/500000)⟩⟩, .regular ⟨.polynomial 11,[38, 320, 286, 327, 298, 51, 277],⟨areaIndex (2,7,8),true,(30553/250000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 311, 14, 315, 324, 20, 284],⟨areaIndex (3,5,7),true,(19553/100000)⟩⟩, .regular ⟨.polynomial 66,[50, 306, 287, 17, 51, 31, 13],⟨areaIndex (0,7,9),true,(27107/200000)⟩⟩,
   .regular ⟨.polynomial 17,[19, 41, 313, 39, 54, 12, 276],⟨areaIndex (0,1,7),true,(113113/500000)⟩⟩, .regular ⟨.polynomial 42,[329, 42, 299, 40, 327, 21, 247],⟨areaIndex (0,4,7),true,(38893/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(38893/250000)⟩, ⟨areaIndex (0,1,7),true,(113113/500000)⟩, ⟨areaIndex (0,7,9),true,(27107/200000)⟩,
   ⟨areaIndex (3,5,7),true,(19553/100000)⟩, ⟨areaIndex (2,7,8),true,(30553/250000)⟩, ⟨areaIndex (1,7,8),true,(56407/500000)⟩,
   ⟨areaIndex (4,5,8),true,(82529/500000)⟩, ⟨areaIndex (1,5,8),true,(24771/250000)⟩, ⟨areaIndex (0,5,8),true,(15133/125000)⟩,
   ⟨areaIndex (4,5,9),true,(273323/1000000)⟩, ⟨areaIndex (2,4,7),true,(6421/62500)⟩, ⟨areaIndex (1,2,4),true,(107981/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 43,[330, 303, 32, 41, 325, 23, 278],⟨areaIndex (0,3,8),true,(130927/1000000)⟩⟩, .regular ⟨.polynomial 53,[1, 304, 39, 42, 326, 44, 279],⟨areaIndex (0,7,8),true,(101227/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[321, 45, 302, 16, 317, 25, 280],⟨areaIndex (1,3,7),true,(138087/1000000)⟩⟩, .regular ⟨.polynomial 44,[4, 3, 318],⟨areaIndex (0,1,4),true,(237399/500000)⟩⟩,
   .regular ⟨.polynomial 63,[17, 332, 38],⟨areaIndex (0,2,3),true,(51057/100000)⟩⟩, .regular ⟨.polynomial 22,[330, 13, 11],⟨areaIndex (0,4,5),true,(189561/500000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 4, 297],⟨areaIndex (0,5,7),true,(315291/1000000)⟩⟩, .regular ⟨.polynomial 54,[322, 12, 45],⟨areaIndex (1,4,8),true,(20549/62500)⟩⟩,
   .regular ⟨.polynomial 46,[15, 13, 299],⟨areaIndex (1,5,7),true,(152449/500000)⟩⟩, .regular ⟨.polynomial 47,[287, 312, 15],⟨areaIndex (2,4,8),false,(623519/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 14, 48],⟨areaIndex (2,4,8),true,(173959/500000)⟩⟩, .regular ⟨.polynomial 24,[314, 15, 302],⟨areaIndex (2,5,7),true,(77053/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(77053/250000)⟩, ⟨areaIndex (2,4,8),true,(173959/500000)⟩, ⟨areaIndex (2,4,8),false,(623519/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(152449/500000)⟩, ⟨areaIndex (1,4,8),true,(20549/62500)⟩, ⟨areaIndex (0,5,7),true,(315291/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(189561/500000)⟩, ⟨areaIndex (0,2,3),true,(51057/100000)⟩, ⟨areaIndex (0,1,4),true,(237399/500000)⟩,
   ⟨areaIndex (1,3,7),true,(138087/1000000)⟩, ⟨areaIndex (0,7,8),true,(101227/1000000)⟩, ⟨areaIndex (0,3,8),true,(130927/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 55,[21],⟨areaIndex (2,5,9),false,(726677/1000000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (0,2,5),true,(189561/500000)⟩⟩,
   .regular ⟨.polynomial 49,[36],⟨areaIndex (2,3,4),false,(13859/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[304, 12, 343, 16, 9, 39, 316],⟨areaIndex (4,5,7),true,(217063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[305, 13, 344, 17, 341, 8, 48],⟨areaIndex (4,7,8),true,(123179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[305, 332, 17, 18, 3, 31, 295],⟨areaIndex (2,5,7),false,(65913/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[300, 24, 26, 343, 346, 318, 21],⟨areaIndex (3,7,8),true,(105289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[299, 3, 10, 334, 299],⟨areaIndex (1,5,7),false,(285757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[300, 4, 11, 335, 32, 331, 43],⟨areaIndex (2,3,7),true,(2708/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[301, 5, 12, 336, 32, 43],⟨areaIndex (2,4,7),true,(102839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 313, 27, 29, 341, 323, 322],⟨areaIndex (3,4,8),true,(101551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[271, 26, 11, 2, 18, 9],⟨areaIndex (0,2,7),true,(122971/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(122971/500000)⟩, ⟨areaIndex (3,4,8),true,(101551/1000000)⟩, ⟨areaIndex (2,4,7),true,(102839/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(2708/15625)⟩, ⟨areaIndex (1,5,7),false,(285757/500000)⟩, ⟨areaIndex (3,7,8),true,(105289/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(65913/125000)⟩, ⟨areaIndex (4,7,8),true,(123179/1000000)⟩, ⟨areaIndex (4,5,7),true,(217063/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(13859/50000)⟩, ⟨areaIndex (0,2,5),true,(189561/500000)⟩, ⟨areaIndex (2,5,9),false,(726677/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[302, 8, 12, 2, 360, 20, 358],⟨areaIndex (0,1,7),true,(113241/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[303, 31, 328, 14, 39, 49],⟨areaIndex (1,5,8),true,(49547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[16, 9, 30, 4, 335, 324, 41],⟨areaIndex (3,7,9),true,(132057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[9, 318, 31, 330, 13, 20],⟨areaIndex (0,5,8),true,(15309/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 319, 32, 331, 51, 31],⟨areaIndex (3,5,8),true,(158813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[11, 320, 33, 332, 51, 13],⟨areaIndex (4,5,8),true,(82883/500000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 321],⟨areaIndex (1,4,5),true,(723029/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 322],⟨areaIndex (2,3,5),true,(705139/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 323],⟨areaIndex (2,4,5),true,(723029/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 33, 348],⟨areaIndex (0,1,4),true,(237527/500000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 362, 13],⟨areaIndex (0,2,3),true,(256127/500000)⟩⟩, .regular ⟨.polynomial 33,[34, 7, 6],⟨areaIndex (0,3,5),true,(103053/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(103053/250000)⟩, ⟨areaIndex (0,2,3),true,(256127/500000)⟩, ⟨areaIndex (0,1,4),true,(237527/500000)⟩,
   ⟨areaIndex (2,4,5),true,(723029/1000000)⟩, ⟨areaIndex (2,3,5),true,(705139/1000000)⟩, ⟨areaIndex (1,4,5),true,(723029/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(82883/500000)⟩, ⟨areaIndex (3,5,8),true,(158813/1000000)⟩, ⟨areaIndex (0,5,8),true,(15309/125000)⟩,
   ⟨areaIndex (3,7,9),true,(132057/1000000)⟩, ⟨areaIndex (1,5,8),true,(49547/500000)⟩, ⟨areaIndex (0,1,7),true,(113241/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 64,[364, 38, 9],⟨areaIndex (0,3,9),true,(22537/62500)⟩⟩, .regular ⟨.polynomial 34,[9, 35, 328],⟨areaIndex (0,5,7),true,(316699/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 43, 329],⟨areaIndex (1,5,7),true,(76227/250000)⟩⟩, .regular ⟨.polynomial 35,[20, 12, 329],⟨areaIndex (3,8,9),true,(165173/500000)⟩⟩,
   .regular ⟨.polynomial 36,[376, 7, 26, 51, 326],⟨areaIndex (1,2,5),true,(122711/1000000)⟩⟩, .regular ⟨.polynomial 59,[6, 29, 27, 20, 289],⟨areaIndex (0,2,7),true,(49303/200000)⟩⟩,
   .regular ⟨.polynomial 51,[28, 347, 373, 9, 328],⟨areaIndex (2,5,9),true,(29067/250000)⟩⟩, .regular ⟨.polynomial 6,[2, 352, 363, 11, 30],⟨areaIndex (1,2,3),true,(26487/250000)⟩⟩,
   .regular ⟨.polynomial 61,[3, 349, 364, 11, 31],⟨areaIndex (1,2,4),true,(108237/1000000)⟩⟩, .regular ⟨.polynomial 37,[0, 29, 360, 12, 325],⟨areaIndex (2,4,7),true,(25731/250000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 344, 351, 347, 31],⟨areaIndex (4,5,9),true,(54759/200000)⟩⟩, .regular ⟨.polynomial 38,[33, 338, 9, 350, 29],⟨areaIndex (0,5,8),true,(122721/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(122721/1000000)⟩, ⟨areaIndex (4,5,9),true,(54759/200000)⟩, ⟨areaIndex (2,4,7),true,(25731/250000)⟩,
   ⟨areaIndex (1,2,4),true,(108237/1000000)⟩, ⟨areaIndex (1,2,3),true,(26487/250000)⟩, ⟨areaIndex (2,5,9),true,(29067/250000)⟩,
   ⟨areaIndex (0,2,7),true,(49303/200000)⟩, ⟨areaIndex (1,2,5),true,(122711/1000000)⟩, ⟨areaIndex (3,8,9),true,(165173/500000)⟩,
   ⟨areaIndex (1,5,7),true,(76227/250000)⟩, ⟨areaIndex (0,5,7),true,(316699/1000000)⟩, ⟨areaIndex (0,3,9),true,(22537/62500)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 39,[7, 18, 17, 351, 326],⟨areaIndex (1,5,8),true,(24837/250000)⟩⟩, .regular ⟨.polynomial 10,[16, 340, 352, 33, 31],⟨areaIndex (4,5,8),true,(82901/500000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 375, 341, 16, 1, 50, 332],⟨areaIndex (1,7,8),true,(22681/200000)⟩⟩, .regular ⟨.polynomial 11,[39, 376, 342, 383, 354, 51, 333],⟨areaIndex (2,7,8),true,(30583/250000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 367, 14, 371, 380, 21, 340],⟨areaIndex (3,5,7),true,(196559/1000000)⟩⟩, .regular ⟨.polynomial 17,[19, 41, 368, 39, 53, 12, 331],⟨areaIndex (0,1,7),true,(45547/200000)⟩⟩,
   .regular ⟨.polynomial 42,[384, 42, 354, 40, 382, 21, 302],⟨areaIndex (0,4,7),true,(78017/500000)⟩⟩, .regular ⟨.polynomial 43,[385, 358, 32, 41, 380, 23, 333],⟨areaIndex (0,3,8),true,(26283/200000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 13, 16, 42, 19, 359, 304],⟨areaIndex (0,8,9),true,(95951/500000)⟩⟩, .regular ⟨.polynomial 53,[2, 360, 40, 43, 382, 45, 335],⟨areaIndex (0,7,8),true,(101947/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[377, 46, 358, 17, 373, 26, 336],⟨areaIndex (1,3,7),true,(138219/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 4, 374],⟨areaIndex (0,1,4),true,(476769/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(476769/1000000)⟩, ⟨areaIndex (1,3,7),true,(138219/1000000)⟩, ⟨areaIndex (0,7,8),true,(101947/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(95951/500000)⟩, ⟨areaIndex (0,3,8),true,(26283/200000)⟩, ⟨areaIndex (0,4,7),true,(78017/500000)⟩,
   ⟨areaIndex (0,1,7),true,(45547/200000)⟩, ⟨areaIndex (3,5,7),true,(196559/1000000)⟩, ⟨areaIndex (2,7,8),true,(30583/250000)⟩,
   ⟨areaIndex (1,7,8),true,(22681/200000)⟩, ⟨areaIndex (4,5,8),true,(82901/500000)⟩, ⟨areaIndex (1,5,8),true,(24837/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 63,[18, 388, 39],⟨areaIndex (0,2,3),true,(512827/1000000)⟩⟩, .regular ⟨.polynomial 22,[386, 13, 11],⟨areaIndex (0,4,5),true,(381523/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 4, 353],⟨areaIndex (0,5,7),true,(79417/250000)⟩⟩, .regular ⟨.polynomial 54,[378, 12, 46],⟨areaIndex (1,4,8),true,(20599/62500)⟩⟩,
   .regular ⟨.polynomial 46,[15, 13, 355],⟨areaIndex (1,5,7),true,(305753/1000000)⟩⟩, .regular ⟨.polynomial 47,[343, 368, 15],⟨areaIndex (2,4,8),false,(24911/40000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 14, 49],⟨areaIndex (2,4,8),true,(69687/200000)⟩⟩, .regular ⟨.polynomial 24,[370, 15, 358],⟨areaIndex (2,5,7),true,(77083/250000)⟩⟩,
   .regular ⟨.polynomial 55,[21],⟨areaIndex (2,5,9),false,(145241/200000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (0,2,5),true,(381523/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[37],⟨areaIndex (2,3,4),false,(276971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[360, 12, 399, 17, 9, 40, 372],⟨areaIndex (4,5,7),true,(43511/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(43511/200000)⟩, ⟨areaIndex (2,3,4),false,(276971/1000000)⟩, ⟨areaIndex (0,2,5),true,(381523/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(145241/200000)⟩, ⟨areaIndex (2,5,7),true,(77083/250000)⟩, ⟨areaIndex (2,4,8),true,(69687/200000)⟩,
   ⟨areaIndex (2,4,8),false,(24911/40000)⟩, ⟨areaIndex (1,5,7),true,(305753/1000000)⟩, ⟨areaIndex (1,4,8),true,(20599/62500)⟩,
   ⟨areaIndex (0,5,7),true,(79417/250000)⟩, ⟨areaIndex (0,4,5),true,(381523/1000000)⟩, ⟨areaIndex (0,2,3),true,(512827/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[361, 13, 400, 18, 397, 8, 49],⟨areaIndex (4,7,8),true,(123293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[361, 388, 18, 19, 3, 32, 351],⟨areaIndex (2,5,7),false,(52627/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[356, 24, 26, 399, 402, 374, 21],⟨areaIndex (3,7,8),true,(26353/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[355, 3, 10, 390, 355],⟨areaIndex (1,5,7),false,(285511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[356, 4, 11, 391, 32, 387, 44],⟨areaIndex (2,3,7),true,(43371/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[357, 5, 12, 392, 32, 44],⟨areaIndex (2,4,7),true,(12873/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 369, 27, 29, 397, 379, 378],⟨areaIndex (3,4,8),true,(101559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[327, 26, 11, 2, 18, 9],⟨areaIndex (0,2,7),true,(61827/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[358, 30, 383, 13, 39, 49],⟨areaIndex (1,5,8),true,(99353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[15, 8, 29, 3, 390, 379, 41],⟨areaIndex (3,7,9),true,(16531/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[8, 373, 30, 385, 12, 19],⟨areaIndex (0,5,8),true,(123557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 374, 31, 386, 51, 30],⟨areaIndex (3,5,8),true,(159343/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(159343/1000000)⟩, ⟨areaIndex (0,5,8),true,(123557/1000000)⟩, ⟨areaIndex (3,7,9),true,(16531/125000)⟩,
   ⟨areaIndex (1,5,8),true,(99353/1000000)⟩, ⟨areaIndex (0,2,7),true,(61827/250000)⟩, ⟨areaIndex (3,4,8),true,(101559/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(12873/125000)⟩, ⟨areaIndex (2,3,7),true,(43371/250000)⟩, ⟨areaIndex (1,5,7),false,(285511/500000)⟩,
   ⟨areaIndex (3,7,8),true,(26353/250000)⟩, ⟨areaIndex (2,5,7),false,(52627/100000)⟩, ⟨areaIndex (4,7,8),true,(123293/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[10, 375, 32, 387, 51, 12],⟨areaIndex (4,5,8),true,(33243/200000)⟩⟩, .regular ⟨.polynomial 28,[12, 376],⟨areaIndex (1,4,5),true,(723143/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 377],⟨areaIndex (2,3,5),true,(352631/500000)⟩⟩, .regular ⟨.polynomial 30,[14, 378],⟨areaIndex (2,4,5),true,(723143/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[8, 416, 11],⟨areaIndex (0,2,3),true,(8028/15625)⟩⟩, .regular ⟨.polynomial 33,[33, 6, 5],⟨areaIndex (0,3,5),true,(82863/200000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 32, 381],⟨areaIndex (0,5,7),true,(39813/125000)⟩⟩, .regular ⟨.polynomial 50,[10, 40, 382],⟨areaIndex (1,5,7),true,(152879/500000)⟩⟩,
   .regular ⟨.polynomial 57,[340, 395, 8],⟨areaIndex (2,3,8),false,(654657/1000000)⟩⟩, .regular ⟨.polynomial 35,[18, 11, 383],⟨areaIndex (3,8,9),true,(16533/50000)⟩⟩,
   .regular ⟨.polynomial 36,[430, 6, 24, 49, 380],⟨areaIndex (1,2,5),true,(15391/125000)⟩⟩, .regular ⟨.polynomial 59,[6, 27, 25, 18, 343],⟨areaIndex (0,2,7),true,(61909/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(61909/250000)⟩, ⟨areaIndex (1,2,5),true,(15391/125000)⟩, ⟨areaIndex (3,8,9),true,(16533/50000)⟩,
   ⟨areaIndex (2,3,8),false,(654657/1000000)⟩, ⟨areaIndex (1,5,7),true,(152879/500000)⟩, ⟨areaIndex (0,5,7),true,(39813/125000)⟩,
   ⟨areaIndex (0,3,5),true,(82863/200000)⟩, ⟨areaIndex (0,2,3),true,(8028/15625)⟩, ⟨areaIndex (2,4,5),true,(723143/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(352631/500000)⟩, ⟨areaIndex (1,4,5),true,(723143/1000000)⟩, ⟨areaIndex (4,5,8),true,(33243/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 6,[1, 405, 416, 9, 27],⟨areaIndex (1,2,3),true,(53043/500000)⟩⟩, .regular ⟨.polynomial 61,[2, 402, 417, 9, 28],⟨areaIndex (1,2,4),true,(13547/125000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 26, 413, 10, 378],⟨areaIndex (2,4,7),true,(103031/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 397, 404, 400, 28],⟨areaIndex (4,5,9),true,(6851/25000)⟩⟩,
   .regular ⟨.polynomial 38,[30, 391, 9, 403, 26],⟨areaIndex (0,5,8),true,(24741/200000)⟩⟩, .regular ⟨.polynomial 39,[6, 16, 15, 404, 379],⟨areaIndex (1,5,8),true,(99501/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 393, 405, 30, 28],⟨areaIndex (4,5,8),true,(33247/200000)⟩⟩, .regular ⟨.polynomial 40,[11, 428, 394, 43, 1, 48, 385],⟨areaIndex (1,7,8),true,(56901/500000)⟩⟩,
   .regular ⟨.polynomial 11,[36, 429, 395, 436, 407, 49, 386],⟨areaIndex (2,7,8),true,(61201/500000)⟩⟩, .regular ⟨.polynomial 14,[15, 420, 14, 424, 433, 19, 393],⟨areaIndex (3,5,7),true,(98583/500000)⟩⟩,
   .regular ⟨.polynomial 66,[48, 415, 396, 17, 49, 29, 13],⟨areaIndex (0,7,9),true,(5533/40000)⟩⟩, .regular ⟨.polynomial 17,[47, 39, 422, 37, 52, 12, 385],⟨areaIndex (0,1,7),true,(228791/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(228791/1000000)⟩, ⟨areaIndex (0,7,9),true,(5533/40000)⟩, ⟨areaIndex (3,5,7),true,(98583/500000)⟩,
   ⟨areaIndex (2,7,8),true,(61201/500000)⟩, ⟨areaIndex (1,7,8),true,(56901/500000)⟩, ⟨areaIndex (4,5,8),true,(33247/200000)⟩,
   ⟨areaIndex (1,5,8),true,(99501/1000000)⟩, ⟨areaIndex (0,5,8),true,(24741/200000)⟩, ⟨areaIndex (4,5,9),true,(6851/25000)⟩,
   ⟨areaIndex (2,4,7),true,(103031/1000000)⟩, ⟨areaIndex (1,2,4),true,(13547/125000)⟩, ⟨areaIndex (1,2,3),true,(53043/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 42,[438, 40, 408, 38, 436, 20, 356],⟨areaIndex (0,4,7),true,(156309/1000000)⟩⟩, .regular ⟨.polynomial 43,[439, 412, 30, 39, 434, 22, 387],⟨areaIndex (0,3,8),true,(32927/250000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 413, 37, 40, 435, 42, 388],⟨areaIndex (0,7,8),true,(51187/500000)⟩⟩, .regular ⟨.polynomial 18,[430, 43, 411, 16, 426, 24, 389],⟨areaIndex (1,3,7),true,(17287/125000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 3, 427],⟨areaIndex (0,1,4),true,(4781/10000)⟩⟩, .regular ⟨.polynomial 63,[17, 441, 36],⟨areaIndex (0,2,3),true,(12853/25000)⟩⟩,
   .regular ⟨.polynomial 22,[439, 13, 11],⟨areaIndex (0,4,5),true,(19147/50000)⟩⟩, .regular ⟨.polynomial 45,[14, 4, 406],⟨areaIndex (0,5,7),true,(319079/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[431, 12, 43],⟨areaIndex (1,4,8),true,(66019/200000)⟩⟩, .regular ⟨.polynomial 46,[15, 13, 408],⟨areaIndex (1,5,7),true,(306303/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[396, 421, 15],⟨areaIndex (2,4,8),false,(311171/500000)⟩⟩, .regular ⟨.polynomial 48,[20, 14, 46],⟨areaIndex (2,4,8),true,(174363/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(174363/500000)⟩, ⟨areaIndex (2,4,8),false,(311171/500000)⟩, ⟨areaIndex (1,5,7),true,(306303/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(66019/200000)⟩, ⟨areaIndex (0,5,7),true,(319079/1000000)⟩, ⟨areaIndex (0,4,5),true,(19147/50000)⟩,
   ⟨areaIndex (0,2,3),true,(12853/25000)⟩, ⟨areaIndex (0,1,4),true,(4781/10000)⟩, ⟨areaIndex (1,3,7),true,(17287/125000)⟩,
   ⟨areaIndex (0,7,8),true,(51187/500000)⟩, ⟨areaIndex (0,3,8),true,(32927/250000)⟩, ⟨areaIndex (0,4,7),true,(156309/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 24,[423, 15, 411],⟨areaIndex (2,5,7),true,(154201/500000)⟩⟩, .regular ⟨.polynomial 55,[21],⟨areaIndex (2,5,9),false,(18149/25000)⟩⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (0,2,5),true,(19147/50000)⟩⟩, .regular ⟨.polynomial 49,[35],⟨areaIndex (2,3,4),false,(276857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[413, 12, 452, 16, 9, 38, 425],⟨areaIndex (4,5,7),true,(43569/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[414, 13, 453, 17, 450, 8, 46],⟨areaIndex (4,7,8),true,(123367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[414, 441, 17, 18, 3, 31, 404],⟨areaIndex (2,5,7),false,(525657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[409, 24, 26, 452, 455, 427, 21],⟨areaIndex (3,7,8),true,(21097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[408, 3, 10, 443, 408],⟨areaIndex (1,5,7),false,(142683/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[409, 4, 11, 444, 32, 440, 42],⟨areaIndex (2,3,7),true,(173581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[410, 5, 12, 445, 32, 42],⟨areaIndex (2,4,7),true,(51533/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 422, 27, 29, 450, 432, 431],⟨areaIndex (3,4,8),true,(101563/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(101563/1000000)⟩, ⟨areaIndex (2,4,7),true,(51533/500000)⟩, ⟨areaIndex (2,3,7),true,(173581/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(142683/250000)⟩, ⟨areaIndex (3,7,8),true,(21097/200000)⟩, ⟨areaIndex (2,5,7),false,(525657/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(123367/1000000)⟩, ⟨areaIndex (4,5,7),true,(43569/200000)⟩, ⟨areaIndex (2,3,4),false,(276857/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(19147/50000)⟩, ⟨areaIndex (2,5,9),false,(18149/25000)⟩, ⟨areaIndex (2,5,7),true,(154201/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[380, 26, 11, 2, 18, 9],⟨areaIndex (0,2,7),true,(2481/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[381, 27, 12, 3, 36, 414],⟨areaIndex (1,3,7),false,(207591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[412, 31, 437, 14, 36, 414],⟨areaIndex (1,4,8),false,(601907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[413, 32, 438, 15, 40, 49],⟨areaIndex (1,5,8),true,(6219/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[17, 10, 31, 5, 445, 434, 42],⟨areaIndex (3,7,9),true,(66179/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[10, 428, 32, 440, 14, 21],⟨areaIndex (0,5,8),true,(62101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[11, 429, 33, 441, 41, 419, 4],⟨areaIndex (1,3,8),false,(173623/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 430, 34, 442, 52, 33],⟨areaIndex (3,5,8),true,(79829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[13, 431, 35, 443, 52, 15],⟨areaIndex (4,5,8),true,(2081/12500)⟩⟩, .regular ⟨.polynomial 28,[15, 432],⟨areaIndex (1,4,5),true,(723217/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 433],⟨areaIndex (2,3,5),true,(141067/200000)⟩⟩, .regular ⟨.polynomial 30,[17, 434],⟨areaIndex (2,4,5),true,(723217/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(723217/1000000)⟩, ⟨areaIndex (2,3,5),true,(141067/200000)⟩, ⟨areaIndex (1,4,5),true,(723217/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(2081/12500)⟩, ⟨areaIndex (3,5,8),true,(79829/500000)⟩, ⟨areaIndex (1,3,8),false,(173623/250000)⟩,
   ⟨areaIndex (0,5,8),true,(62101/500000)⟩, ⟨areaIndex (3,7,9),true,(66179/500000)⟩, ⟨areaIndex (1,5,8),true,(6219/62500)⟩,
   ⟨areaIndex (1,4,8),false,(601907/1000000)⟩, ⟨areaIndex (1,3,7),false,(207591/500000)⟩, ⟨areaIndex (0,2,7),true,(2481/10000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 56,[11, 472, 14],⟨areaIndex (0,2,3),true,(514681/1000000)⟩⟩, .regular ⟨.polynomial 33,[35, 7, 5],⟨areaIndex (0,3,5),true,(25973/62500)⟩⟩,
   .regular ⟨.polynomial 64,[474, 39, 9],⟨areaIndex (0,3,9),true,(363683/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 36, 438],⟨areaIndex (0,5,7),true,(39947/125000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 44, 439],⟨areaIndex (1,5,7),true,(153153/500000)⟩⟩, .regular ⟨.polynomial 35,[21, 12, 439],⟨areaIndex (3,8,9),true,(330843/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[486, 6, 27, 52, 436],⟨areaIndex (1,2,5),true,(12337/100000)⟩⟩, .regular ⟨.polynomial 59,[6, 30, 28, 21, 399],⟨areaIndex (0,2,7),true,(24829/100000)⟩⟩,
   .regular ⟨.polynomial 51,[29, 457, 483, 8, 438],⟨areaIndex (2,5,9),true,(116691/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 462, 473, 10, 31],⟨areaIndex (1,2,3),true,(53081/500000)⟩⟩,
   .regular ⟨.polynomial 61,[3, 459, 474, 10, 32],⟨areaIndex (1,2,4),true,(108453/1000000)⟩⟩, .regular ⟨.polynomial 37,[0, 30, 470, 11, 435],⟨areaIndex (2,4,7),true,(103093/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(103093/1000000)⟩, ⟨areaIndex (1,2,4),true,(108453/1000000)⟩, ⟨areaIndex (1,2,3),true,(53081/500000)⟩,
   ⟨areaIndex (2,5,9),true,(116691/1000000)⟩, ⟨areaIndex (0,2,7),true,(24829/100000)⟩, ⟨areaIndex (1,2,5),true,(12337/100000)⟩,
   ⟨areaIndex (3,8,9),true,(330843/1000000)⟩, ⟨areaIndex (1,5,7),true,(153153/500000)⟩, ⟨areaIndex (0,5,7),true,(39947/125000)⟩,
   ⟨areaIndex (0,3,9),true,(363683/1000000)⟩, ⟨areaIndex (0,3,5),true,(25973/62500)⟩, ⟨areaIndex (0,2,3),true,(514681/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 52,[12, 454, 461, 457, 32],⟨areaIndex (4,5,9),true,(137089/500000)⟩⟩, .regular ⟨.polynomial 38,[34, 448, 9, 460, 30],⟨areaIndex (0,5,8),true,(12429/100000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 17, 16, 461, 436],⟨areaIndex (1,5,8),true,(99591/1000000)⟩⟩, .regular ⟨.polynomial 10,[15, 450, 462, 34, 32],⟨areaIndex (4,5,8),true,(83247/500000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 485, 451, 47, 1, 51, 442],⟨areaIndex (1,7,8),true,(114081/1000000)⟩⟩, .regular ⟨.polynomial 11,[40, 486, 452, 493, 464, 52, 443],⟨areaIndex (2,7,8),true,(122443/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 477, 14, 481, 490, 20, 450],⟨areaIndex (3,5,7),true,(24691/125000)⟩⟩, .regular ⟨.polynomial 17,[50, 42, 478, 40, 54, 12, 441],⟨areaIndex (0,1,7),true,(9181/40000)⟩⟩,
   .regular ⟨.polynomial 42,[494, 43, 464, 41, 492, 20, 412],⟨areaIndex (0,4,7),true,(19559/125000)⟩⟩, .regular ⟨.polynomial 43,[495, 468, 33, 42, 490, 22, 443],⟨areaIndex (0,3,8),true,(131881/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 13, 16, 43, 19, 469, 414],⟨areaIndex (0,8,9),true,(193941/1000000)⟩⟩, .regular ⟨.polynomial 53,[2, 470, 41, 44, 492, 46, 445],⟨areaIndex (0,7,8),true,(102629/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(102629/1000000)⟩, ⟨areaIndex (0,8,9),true,(193941/1000000)⟩, ⟨areaIndex (0,3,8),true,(131881/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(19559/125000)⟩, ⟨areaIndex (0,1,7),true,(9181/40000)⟩, ⟨areaIndex (3,5,7),true,(24691/125000)⟩,
   ⟨areaIndex (2,7,8),true,(122443/1000000)⟩, ⟨areaIndex (1,7,8),true,(114081/1000000)⟩, ⟨areaIndex (4,5,8),true,(83247/500000)⟩,
   ⟨areaIndex (1,5,8),true,(99591/1000000)⟩, ⟨areaIndex (0,5,8),true,(12429/100000)⟩, ⟨areaIndex (4,5,9),true,(137089/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 18,[487, 47, 468, 17, 483, 25, 446],⟨areaIndex (1,3,7),true,(138341/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 4, 484],⟨areaIndex (0,1,4),true,(478997/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[18, 498, 40],⟨areaIndex (0,2,3),true,(514871/1000000)⟩⟩, .regular ⟨.polynomial 22,[496, 13, 11],⟨areaIndex (0,4,5),true,(47973/125000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 4, 463],⟨areaIndex (0,5,7),true,(319919/1000000)⟩⟩, .regular ⟨.polynomial 54,[488, 12, 47],⟨areaIndex (1,4,8),true,(20653/62500)⟩⟩,
   .regular ⟨.polynomial 46,[15, 13, 465],⟨areaIndex (1,5,7),true,(19167/62500)⟩⟩, .regular ⟨.polynomial 48,[19, 13, 49],⟨areaIndex (2,4,8),true,(348903/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[479, 14, 467],⟨areaIndex (2,5,7),true,(308443/1000000)⟩⟩, .regular ⟨.polynomial 55,[20],⟨areaIndex (2,5,9),false,(362911/500000)⟩⟩,
   .support 67 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [28, 39] ⟨areaIndex (1,3,9),true,(106241/1000000)⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (0,2,5),true,(47973/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(47973/125000)⟩, ⟨areaIndex (1,3,9),true,(106241/1000000)⟩, ⟨areaIndex (2,5,9),false,(362911/500000)⟩,
   ⟨areaIndex (2,5,7),true,(308443/1000000)⟩, ⟨areaIndex (2,4,8),true,(348903/1000000)⟩, ⟨areaIndex (1,5,7),true,(19167/62500)⟩,
   ⟨areaIndex (1,4,8),true,(20653/62500)⟩, ⟨areaIndex (0,5,7),true,(319919/1000000)⟩, ⟨areaIndex (0,4,5),true,(47973/125000)⟩,
   ⟨areaIndex (0,2,3),true,(514871/1000000)⟩, ⟨areaIndex (0,1,4),true,(478997/1000000)⟩, ⟨areaIndex (1,3,7),true,(138341/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 27,[37],⟨areaIndex (3,4,5),false,(58933/200000)⟩⟩, .regular ⟨.polynomial 49,[37],⟨areaIndex (2,3,4),false,(276783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[471, 13, 510, 18, 10, 40, 483],⟨areaIndex (4,5,7),true,(109009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[472, 14, 511, 19, 508, 9, 51],⟨areaIndex (4,7,8),true,(61709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[472, 499, 19, 20, 4, 33, 462],⟨areaIndex (2,5,7),false,(262647/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[467, 25, 27, 510, 513, 485, 22],⟨areaIndex (3,7,8),true,(13191/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,0,4, false⟩,[466, 3, 11, 501, 474, 14],⟨areaIndex (0,4,7),false,(190663/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[467, 4, 12, 502, 33, 498, 44],⟨areaIndex (2,3,7),true,(34727/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[468, 5, 13, 503, 33, 44],⟨areaIndex (2,4,7),true,(20623/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,3,9, true⟩,[54, 5, 28, 504, 10, 487, 39],⟨areaIndex (3,7,9),true,(132463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[438, 27, 13, 2, 19, 10],⟨areaIndex (0,2,7),true,(248563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[469, 8, 14, 2, 9, 10],⟨areaIndex (3,4,7),false,(187147/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(187147/1000000)⟩, ⟨areaIndex (0,2,7),true,(248563/1000000)⟩, ⟨areaIndex (3,7,9),true,(132463/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(20623/200000)⟩, ⟨areaIndex (2,3,7),true,(34727/200000)⟩, ⟨areaIndex (0,4,7),false,(190663/500000)⟩,
   ⟨areaIndex (3,7,8),true,(13191/125000)⟩, ⟨areaIndex (2,5,7),false,(262647/500000)⟩, ⟨areaIndex (4,7,8),true,(61709/500000)⟩,
   ⟨areaIndex (4,5,7),true,(109009/500000)⟩, ⟨areaIndex (2,3,4),false,(276783/1000000)⟩, ⟨areaIndex (3,4,5),false,(58933/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[470, 32, 495, 16, 41, 50],⟨areaIndex (1,5,8),true,(99593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[8, 484, 31, 496, 13, 20],⟨areaIndex (0,5,8),true,(62293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 485, 32, 497, 51, 31],⟨areaIndex (3,5,8),true,(79923/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[10, 486, 33, 498, 51, 12],⟨areaIndex (4,5,8),true,(166639/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 487],⟨areaIndex (1,4,5),true,(180817/250000)⟩⟩, .regular ⟨.polynomial 29,[11, 488],⟨areaIndex (2,3,5),true,(352689/500000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 489],⟨areaIndex (2,4,5),true,(180817/250000)⟩⟩, .regular ⟨.polynomial 56,[8, 527, 11],⟨areaIndex (0,2,3),true,(257599/500000)⟩⟩,
   .regular ⟨.polynomial 33,[34, 6, 5],⟨areaIndex (0,3,5),true,(416313/1000000)⟩⟩, .regular ⟨.polynomial 34,[7, 33, 492],⟨areaIndex (0,5,7),true,(64043/200000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 41, 493],⟨areaIndex (1,5,7),true,(153337/500000)⟩⟩, .regular ⟨.polynomial 57,[451, 506, 8],⟨areaIndex (2,3,8),false,(327077/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(327077/500000)⟩, ⟨areaIndex (1,5,7),true,(153337/500000)⟩, ⟨areaIndex (0,5,7),true,(64043/200000)⟩,
   ⟨areaIndex (0,3,5),true,(416313/1000000)⟩, ⟨areaIndex (0,2,3),true,(257599/500000)⟩, ⟨areaIndex (2,4,5),true,(180817/250000)⟩,
   ⟨areaIndex (2,3,5),true,(352689/500000)⟩, ⟨areaIndex (1,4,5),true,(180817/250000)⟩, ⟨areaIndex (4,5,8),true,(166639/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(79923/500000)⟩, ⟨areaIndex (0,5,8),true,(62293/500000)⟩, ⟨areaIndex (1,5,8),true,(99593/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 35,[18, 14, 494],⟨areaIndex (3,8,9),true,(330991/1000000)⟩⟩, .regular ⟨.polynomial 36,[541, 6, 25, 50, 491],⟨areaIndex (1,2,5),true,(123513/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 515, 526, 8, 28],⟨areaIndex (1,2,3),true,(53103/500000)⟩⟩, .regular ⟨.polynomial 61,[1, 512, 527, 8, 29],⟨areaIndex (1,2,4),true,(54249/500000)⟩⟩,
   .regular ⟨.polynomial 38,[28, 499, 6, 511, 23],⟨areaIndex (0,5,8),true,(62319/500000)⟩⟩, .regular ⟨.polynomial 39,[3, 13, 12, 512, 487],⟨areaIndex (1,5,8),true,(49823/500000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 501, 513, 27, 25],⟨areaIndex (4,5,8),true,(20831/125000)⟩⟩, .regular ⟨.polynomial 40,[8, 536, 502, 41, 1, 46, 493],⟨areaIndex (1,7,8),true,(22853/200000)⟩⟩,
   .regular ⟨.polynomial 11,[35, 537, 503, 544, 515, 47, 494],⟨areaIndex (2,7,8),true,(30617/250000)⟩⟩, .regular ⟨.polynomial 14,[12, 528, 11, 532, 541, 16, 501],⟨areaIndex (3,5,7),true,(39549/200000)⟩⟩,
   .regular ⟨.polynomial 66,[46, 523, 504, 14, 47, 26, 10],⟨areaIndex (0,7,9),true,(69657/500000)⟩⟩, .regular ⟨.polynomial 17,[45, 38, 530, 35, 50, 9, 493],⟨areaIndex (0,1,7),true,(114999/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(114999/500000)⟩, ⟨areaIndex (0,7,9),true,(69657/500000)⟩, ⟨areaIndex (3,5,7),true,(39549/200000)⟩,
   ⟨areaIndex (2,7,8),true,(30617/250000)⟩, ⟨areaIndex (1,7,8),true,(22853/200000)⟩, ⟨areaIndex (4,5,8),true,(20831/125000)⟩,
   ⟨areaIndex (1,5,8),true,(49823/500000)⟩, ⟨areaIndex (0,5,8),true,(62319/500000)⟩, ⟨areaIndex (1,2,4),true,(54249/500000)⟩,
   ⟨areaIndex (1,2,3),true,(53103/500000)⟩, ⟨areaIndex (1,2,5),true,(123513/1000000)⟩, ⟨areaIndex (3,8,9),true,(330991/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 42,[546, 39, 516, 36, 544, 17, 464],⟨areaIndex (0,4,7),true,(156569/1000000)⟩⟩, .regular ⟨.polynomial 53,[0, 520, 33, 37, 542, 40, 495],⟨areaIndex (0,7,8),true,(102783/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[537, 41, 518, 12, 533, 20, 496],⟨areaIndex (1,3,7),true,(138367/1000000)⟩⟩, .regular ⟨.polynomial 68,[547, 32, 27],⟨areaIndex (0,3,4),false,(475473/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[548, 5, 30],⟨areaIndex (0,3,9),true,(364777/1000000)⟩⟩, .regular ⟨.polynomial 22,[546, 12, 10],⟨areaIndex (0,4,5),true,(192143/500000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 4, 513],⟨areaIndex (0,5,7),true,(320421/1000000)⟩⟩, .regular ⟨.polynomial 54,[538, 11, 39],⟨areaIndex (1,4,8),true,(330683/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 12, 515],⟨areaIndex (1,5,7),true,(306911/1000000)⟩⟩, .regular ⟨.polynomial 23,[37, 12, 39],⟨areaIndex (2,3,8),true,(401631/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[529, 13, 517],⟨areaIndex (2,5,7),true,(77117/250000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (0,2,5),true,(192143/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(192143/500000)⟩, ⟨areaIndex (2,5,7),true,(77117/250000)⟩, ⟨areaIndex (2,3,8),true,(401631/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(306911/1000000)⟩, ⟨areaIndex (1,4,8),true,(330683/1000000)⟩, ⟨areaIndex (0,5,7),true,(320421/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(192143/500000)⟩, ⟨areaIndex (0,3,9),true,(364777/1000000)⟩, ⟨areaIndex (0,3,4),false,(475473/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(138367/1000000)⟩, ⟨areaIndex (0,7,8),true,(102783/1000000)⟩, ⟨areaIndex (0,4,7),true,(156569/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 27,[30],⟨areaIndex (3,4,5),false,(147311/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[518, 10, 557, 13, 7, 32, 530],⟨areaIndex (4,5,7),true,(218121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[518, 545, 13, 14, 2, 24, 508],⟨areaIndex (2,5,7),false,(262539/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[511, 1, 6, 546, 24, 542, 33],⟨areaIndex (2,3,7),true,(173667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[512, 2, 7, 547, 24, 33],⟨areaIndex (2,4,7),true,(12893/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[481, 19, 6, 1, 544, 511],⟨areaIndex (2,4,7),false,(174639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[3, 525, 21, 537, 6, 11],⟨areaIndex (0,5,8),true,(24963/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[4, 526, 22, 538, 36, 5],⟨areaIndex (4,5,8),true,(33347/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(33347/200000)⟩, ⟨areaIndex (0,5,8),true,(24963/200000)⟩, ⟨areaIndex (2,4,7),false,(174639/500000)⟩,
   ⟨areaIndex (2,4,7),true,(12893/125000)⟩, ⟨areaIndex (2,3,7),true,(173667/1000000)⟩, ⟨areaIndex (2,5,7),false,(262539/500000)⟩,
   ⟨areaIndex (4,5,7),true,(218121/1000000)⟩, ⟨areaIndex (3,4,5),false,(147311/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(192143/500000)⟩, ⟨areaIndex (0,3,4),false,(475473/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(364777/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(320421/1000000)⟩, ⟨areaIndex (0,5,8),true,(24963/200000)⟩, ⟨areaIndex (0,7,8),true,(102783/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(69657/500000)⟩, ⟨areaIndex (1,4,5),true,(180817/250000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(330683/1000000)⟩, ⟨areaIndex (2,3,8),true,(401631/1000000)⟩, ⟨areaIndex (2,4,7),true,(12893/125000)⟩,
   ⟨areaIndex (2,4,7),false,(174639/500000)⟩, ⟨areaIndex (2,5,7),true,(77117/250000)⟩, ⟨areaIndex (3,4,5),false,(147311/500000)⟩,
   ⟨areaIndex (3,8,9),true,(330991/1000000)⟩, ⟨areaIndex (4,5,7),true,(218121/1000000)⟩, ⟨areaIndex (4,5,8),true,(33347/200000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state42.contains) = true := by decide +kernel
  intro e he
  exact hb43 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppppStage0
