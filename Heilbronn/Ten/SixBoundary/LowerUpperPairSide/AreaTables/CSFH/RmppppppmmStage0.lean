module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppppppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((457237/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((457237/1000000),(881577/1000000)), ((88409/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((281823/1000000),(788577/1000000)), ((119863/1000000),(626253/1000000)), ((21133/200000),(140899/250000)), ((10339/31250),(448587/500000)), ((71/100),(1)), ((119863/1000000),(10856/15625))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(13444436747/15625000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(957476959/1000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(346725160087/500000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (0,1,9),false,(345082484767/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(407671031323/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(457237/1000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (13444436747/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (957476959/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (346725160087/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (345082484767/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (407671031323/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (457237/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 7 2 3 5 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 7 2 4 5 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 8 1 3 4 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 3 5 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 8 1 3 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 2 4 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 5 8 0 2 3 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 0 1 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,1,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,3,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (4,5,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,1,9) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,2,9) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,3,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,5,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (2,8,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (3,5,9) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨2,0,1,4,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨2,0,7,8,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 1 7 2 3 5 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 5 0 3 4 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 8 0 1 7 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 4 8 2 3 5 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 5 8 1 3 4 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 7 9 0 2 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,1,7,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,2,7,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (2,3,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,3,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def terms54 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation55 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 5 9 2 4 7 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 7 8 1 2 3 5

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,3,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,5,7,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,4,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (1,3,5) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 1 3 2 5 7 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 2 5 0 3 4 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 5 9 1 2 7 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,2,4,7)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,3,4,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (1,3,5,7)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (2,3,8) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 4 7 2 3 5 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 7 9 0 2 3 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (2,7,8,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .fan (0,3,5) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (0,4,5) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (4,5,7) 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 7 9 0 2 4 5

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,4,5,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (4,5,7,8)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 1 3 0 5 7 9

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .affine (2,3,5,7)

def clause88 : Clause := [(relation88.index facts true).getD []]

def terms89 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause89 : Clause := [(terms89.index facts).getD []]

theorem clause89_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause89).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms89 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms89,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation90 : Relation := .fan (2,3,5) 7

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .fan (4,5,9) 8

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 4 7 1 2 3 9

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 5 9 0 3 4 8

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨9,0,2,3,5⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 1 7 0 3 4 5

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .six 5 9 2 3 7 8

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .affine (0,2,3,7)

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .affine (1,4,5,7)

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .affine (1,4,7,9)

def clause100 : Clause := [(relation100.index facts true).getD []]

def terms101 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause101 : Clause := [(terms101.index facts).getD []]

theorem clause101_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause101).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms101 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms101,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   clause89_holds S hs,
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   clause101_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 27, 18],⟨areaIndex (2,3,8),false,(771477/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 28, 16],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 30, 17],⟨areaIndex (2,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 2,[37, 29, 34, 33, 6],⟨areaIndex (2,4,9),true,(20383/200000)⟩⟩,
   .regular ⟨.polynomial 3,[34, 29, 33, 31, 2],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 4,[44, 18, 41, 23, 5],⟨areaIndex (1,5,8),true,(111151/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[39, 19, 32, 24, 6],⟨areaIndex (2,5,8),true,(111151/1000000)⟩⟩, .regular ⟨.polynomial 6,[40, 53, 24, 61, 38, 55, 8],⟨areaIndex (0,3,7),true,(115217/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[38, 54, 22, 62, 4, 56, 9],⟨areaIndex (0,4,7),true,(5809/50000)⟩⟩, .regular ⟨.polynomial 8,[49, 56, 31, 67, 48, 58, 13],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩,
   .regular ⟨.polynomial 9,[28, 6, 23, 44, 27, 38, 12],⟨areaIndex (3,8,9),true,(111541/1000000)⟩⟩, .regular ⟨.polynomial 10,[50, 36, 30, 53, 49, 4, 10],⟨areaIndex (1,5,7),true,(32673/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(32673/250000)⟩, ⟨areaIndex (3,8,9),true,(111541/1000000)⟩, ⟨areaIndex (0,3,8),true,(22491/200000)⟩,
   ⟨areaIndex (0,4,7),true,(5809/50000)⟩, ⟨areaIndex (0,3,7),true,(115217/1000000)⟩, ⟨areaIndex (2,5,8),true,(111151/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(111151/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (2,4,9),true,(20383/200000)⟩,
   ⟨areaIndex (2,5,8),false,(509577/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (2,3,8),false,(771477/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[40, 29, 35, 34, 8, 30, 15],⟨areaIndex (4,8,9),true,(14787/125000)⟩⟩, .regular ⟨.polynomial 12,[69, 26, 44, 60, 66, 31, 10],⟨areaIndex (0,3,9),true,(11881/100000)⟩⟩,
   .regular ⟨.polynomial 13,[53, 60, 65, 49, 74, 30, 26],⟨areaIndex (5,7,9),true,(12159/100000)⟩⟩, .regular ⟨.polynomial 14,[74, 7, 53],⟨areaIndex (0,1,3),true,(301217/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 63, 34],⟨areaIndex (0,3,5),true,(59691/200000)⟩⟩, .regular ⟨.polynomial 16,[22, 11, 35],⟨areaIndex (1,3,8),false,(39301/50000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 42, 3],⟨areaIndex (2,5,9),true,(319813/1000000)⟩⟩, .regular ⟨.polynomial 18,[37, 8, 32],⟨areaIndex (3,5,9),true,(297541/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[35, 7, 33],⟨areaIndex (4,5,9),true,(38037/125000)⟩⟩, .regular ⟨.polynomial 20,[51],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,5,9),false,(86963/125000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(680187/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(680187/1000000)⟩, ⟨areaIndex (2,5,9),false,(86963/125000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (4,5,9),true,(38037/125000)⟩, ⟨areaIndex (3,5,9),true,(297541/1000000)⟩, ⟨areaIndex (2,5,9),true,(319813/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(39301/50000)⟩, ⟨areaIndex (0,3,5),true,(59691/200000)⟩, ⟨areaIndex (0,1,3),true,(301217/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(12159/100000)⟩, ⟨areaIndex (0,3,9),true,(11881/100000)⟩, ⟨areaIndex (4,8,9),true,(14787/125000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[74],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 23,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 23,[59],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 24,[57],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[40, 66, 20, 87, 81, 69, 59],⟨areaIndex (2,7,9),true,(22843/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[40, 64, 75, 88, 81, 69, 49],⟨areaIndex (3,4,7),true,(121629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[41, 65, 76, 89, 13, 69, 10],⟨areaIndex (3,5,7),true,(351087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[42, 66, 77, 90, 78, 25, 44],⟨areaIndex (5,7,8),true,(19089/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[41, 61, 23, 86, 18, 63, 52],⟨areaIndex (3,7,9),true,(47861/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[41, 4, 79, 87, 83, 63, 12],⟨areaIndex (4,5,7),true,(5282/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[42, 5, 80, 88, 83, 62, 21],⟨areaIndex (4,7,8),true,(121337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[42, 53, 82, 25, 81, 2, 20],⟨areaIndex (7,8,9),true,(4847/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(4847/50000)⟩, ⟨areaIndex (4,7,8),true,(121337/1000000)⟩, ⟨areaIndex (4,5,7),true,(5282/15625)⟩,
   ⟨areaIndex (3,7,9),true,(47861/500000)⟩, ⟨areaIndex (5,7,8),true,(19089/200000)⟩, ⟨areaIndex (3,5,7),true,(351087/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(121629/1000000)⟩, ⟨areaIndex (2,7,9),true,(22843/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[42, 51, 83, 85, 95, 73, 24],⟨areaIndex (1,7,8),true,(97517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[43, 52, 84, 86, 29, 7, 6],⟨areaIndex (3,7,8),true,(2254/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[43, 7, 26, 76, 83, 71],⟨areaIndex (2,3,7),true,(98157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[21, 1, 2, 77, 80, 70, 62],⟨areaIndex (2,7,9),true,(115007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 58, 33, 72, 101, 24, 100],⟨areaIndex (0,1,8),true,(29629/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[15, 59, 34, 73, 15],⟨areaIndex (2,3,8),false,(702849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[16, 60, 35, 74, 76, 44],⟨areaIndex (2,4,8),false,(167159/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[1, 5, 68, 4, 18, 26, 90],⟨areaIndex (0,5,7),true,(158361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 6, 69, 5, 77, 37],⟨areaIndex (2,5,7),true,(13419/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[47, 11, 0, 74, 76, 65, 25],⟨areaIndex (3,7,9),true,(114577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[48, 61, 39, 74, 24, 23],⟨areaIndex (2,8,9),false,(286589/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[49, 62, 40, 75, 19, 20],⟨areaIndex (3,4,8),false,(267419/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(267419/1000000)⟩, ⟨areaIndex (2,8,9),false,(286589/500000)⟩, ⟨areaIndex (3,7,9),true,(114577/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(13419/125000)⟩, ⟨areaIndex (0,5,7),true,(158361/1000000)⟩, ⟨areaIndex (2,4,8),false,(167159/250000)⟩,
   ⟨areaIndex (2,3,8),false,(702849/1000000)⟩, ⟨areaIndex (0,1,8),true,(29629/250000)⟩, ⟨areaIndex (2,7,9),true,(115007/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(98157/1000000)⟩, ⟨areaIndex (3,7,8),true,(2254/15625)⟩, ⟨areaIndex (1,7,8),true,(97517/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[50, 63, 41, 76, 79, 68, 28],⟨areaIndex (3,8,9),true,(39433/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[6, 14, 74, 78, 79, 42],⟨areaIndex (2,5,7),true,(111987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[7, 15, 75, 79, 22, 2],⟨areaIndex (3,4,7),false,(258073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[4, 15, 11, 76, 112, 10, 108],⟨areaIndex (0,1,7),true,(64149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[28, 65, 39, 67, 107, 27, 105],⟨areaIndex (0,2,8),true,(303369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[29, 66, 40, 68, 55, 49],⟨areaIndex (2,4,8),false,(156643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[30, 67, 41, 69, 84, 35],⟨areaIndex (2,5,8),true,(27723/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[31, 68, 42, 70, 33, 32],⟨areaIndex (2,8,9),false,(5473/10000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 24],⟨areaIndex (1,3,5),true,(174953/250000)⟩⟩, .regular ⟨.polynomial 26,[82, 25],⟨areaIndex (2,3,5),true,(139059/200000)⟩⟩,
   .regular ⟨.polynomial 27,[83, 26],⟨areaIndex (2,4,5),true,(139059/200000)⟩⟩, .regular ⟨.polynomial 28,[7, 51, 97],⟨areaIndex (0,1,3),true,(67303/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(67303/200000)⟩, ⟨areaIndex (2,4,5),true,(139059/200000)⟩, ⟨areaIndex (2,3,5),true,(139059/200000)⟩,
   ⟨areaIndex (1,3,5),true,(174953/250000)⟩, ⟨areaIndex (2,8,9),false,(5473/10000)⟩, ⟨areaIndex (2,5,8),true,(27723/200000)⟩,
   ⟨areaIndex (2,4,8),false,(156643/250000)⟩, ⟨areaIndex (0,2,8),true,(303369/1000000)⟩, ⟨areaIndex (0,1,7),true,(64149/500000)⟩,
   ⟨areaIndex (3,4,7),false,(258073/1000000)⟩, ⟨areaIndex (2,5,7),true,(111987/1000000)⟩, ⟨areaIndex (3,8,9),true,(39433/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 29,[8, 106, 95],⟨areaIndex (0,1,9),true,(157149/500000)⟩⟩, .regular ⟨.polynomial 30,[115, 107, 21],⟨areaIndex (0,2,9),true,(301007/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[100, 99, 32],⟨areaIndex (1,3,4),true,(307629/1000000)⟩⟩, .regular ⟨.polynomial 32,[92, 88, 28],⟨areaIndex (2,4,8),true,(307337/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 24, 49],⟨areaIndex (2,5,9),true,(43573/125000)⟩⟩, .regular ⟨.polynomial 34,[90, 25, 29],⟨areaIndex (2,8,9),true,(304947/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[84, 17, 79],⟨areaIndex (3,5,9),true,(85933/250000)⟩⟩, .regular ⟨.polynomial 36,[128, 8, 42, 111, 76],⟨areaIndex (1,2,5),true,(80823/500000)⟩⟩,
   .regular ⟨.polynomial 37,[129, 4, 15, 112, 77],⟨areaIndex (1,2,8),true,(128431/1000000)⟩⟩, .regular ⟨.polynomial 38,[16, 29, 7, 94, 13],⟨areaIndex (0,2,7),true,(114897/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[114, 101, 111, 104, 48],⟨areaIndex (1,2,3),true,(24157/200000)⟩⟩, .regular ⟨.polynomial 3,[12, 96, 100, 16, 17],⟨areaIndex (2,5,7),true,(61887/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(61887/500000)⟩, ⟨areaIndex (1,2,3),true,(24157/200000)⟩, ⟨areaIndex (0,2,7),true,(114897/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(128431/1000000)⟩, ⟨areaIndex (1,2,5),true,(80823/500000)⟩, ⟨areaIndex (3,5,9),true,(85933/250000)⟩,
   ⟨areaIndex (2,8,9),true,(304947/1000000)⟩, ⟨areaIndex (2,5,9),true,(43573/125000)⟩, ⟨areaIndex (2,4,8),true,(307337/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(307629/1000000)⟩, ⟨areaIndex (0,2,9),true,(301007/1000000)⟩, ⟨areaIndex (0,1,9),true,(157149/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 40,[12, 94, 55, 9, 77],⟨areaIndex (0,3,4),true,(124331/1000000)⟩⟩, .regular ⟨.polynomial 41,[2, 42, 111, 15, 78],⟨areaIndex (2,3,7),true,(108131/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 87, 9, 89, 50],⟨areaIndex (2,5,8),true,(71363/500000)⟩⟩, .regular ⟨.polynomial 43,[113, 41, 112, 44, 24],⟨areaIndex (1,5,7),true,(124169/500000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 122, 9, 6, 107, 32, 53],⟨areaIndex (0,3,7),true,(85441/500000)⟩⟩, .regular ⟨.polynomial 44,[10, 120, 12, 115, 108, 1, 51],⟨areaIndex (1,7,9),true,(1929/20000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 3, 99, 53, 127, 20, 80],⟨areaIndex (0,3,8),true,(12291/100000)⟩⟩, .regular ⟨.polynomial 46,[1, 26, 125, 10, 18, 104, 23],⟨areaIndex (0,1,7),true,(128693/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 16, 15, 101, 111, 95, 54],⟨areaIndex (4,8,9),true,(161751/1000000)⟩⟩, .regular ⟨.polynomial 48,[18, 49, 118, 99, 119, 96, 30],⟨areaIndex (1,5,8),true,(113/625)⟩⟩,
   .regular ⟨.polynomial 49,[24, 128, 65, 42, 57, 36, 92],⟨areaIndex (5,7,9),true,(1859/12500)⟩⟩, .regular ⟨.polynomial 14,[3, 6, 121],⟨areaIndex (0,1,3),true,(15703/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(15703/40000)⟩, ⟨areaIndex (5,7,9),true,(1859/12500)⟩, ⟨areaIndex (1,5,8),true,(113/625)⟩,
   ⟨areaIndex (4,8,9),true,(161751/1000000)⟩, ⟨areaIndex (0,1,7),true,(128693/1000000)⟩, ⟨areaIndex (0,3,8),true,(12291/100000)⟩,
   ⟨areaIndex (1,7,9),true,(1929/20000)⟩, ⟨areaIndex (0,3,7),true,(85441/500000)⟩, ⟨areaIndex (1,5,7),true,(124169/500000)⟩,
   ⟨areaIndex (2,5,8),true,(71363/500000)⟩, ⟨areaIndex (2,3,7),true,(108131/1000000)⟩, ⟨areaIndex (0,3,4),true,(124331/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[4, 130, 6],⟨areaIndex (0,1,9),true,(318143/1000000)⟩⟩, .regular ⟨.polynomial 51,[15, 131, 45],⟨areaIndex (0,2,9),true,(40363/125000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 133, 104],⟨areaIndex (0,3,5),true,(30891/100000)⟩⟩, .regular ⟨.polynomial 52,[61, 12, 105],⟨areaIndex (2,3,8),false,(335637/500000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 113, 50],⟨areaIndex (2,3,8),true,(345387/1000000)⟩⟩, .regular ⟨.polynomial 17,[17, 49, 6],⟨areaIndex (2,5,9),true,(387501/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[105, 9, 103],⟨areaIndex (4,5,9),true,(347751/1000000)⟩⟩, .regular ⟨.polynomial 20,[32],⟨areaIndex (2,4,9),false,(60941/200000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,5,9),false,(652249/1000000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(612499/1000000)⟩⟩,
   .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [28, 40] ⟨areaIndex (2,4,9),true,(118171/1000000)⟩, .regular ⟨.polynomial 23,[37],⟨areaIndex (3,4,5),false,(60941/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(60941/200000)⟩, ⟨areaIndex (2,4,9),true,(118171/1000000)⟩, ⟨areaIndex (4,5,9),false,(612499/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(652249/1000000)⟩, ⟨areaIndex (2,4,9),false,(60941/200000)⟩, ⟨areaIndex (4,5,9),true,(347751/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(387501/1000000)⟩, ⟨areaIndex (2,3,8),true,(345387/1000000)⟩, ⟨areaIndex (2,3,8),false,(335637/500000)⟩,
   ⟨areaIndex (0,3,5),true,(30891/100000)⟩, ⟨areaIndex (0,2,9),true,(40363/125000)⟩, ⟨areaIndex (0,1,9),true,(318143/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[37],⟨areaIndex (2,3,4),false,(60941/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[109, 135, 20, 17, 11, 138, 128],⟨areaIndex (2,7,9),true,(119223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[109, 20, 144, 18, 25, 35, 118],⟨areaIndex (3,4,7),true,(126299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[110, 21, 145, 19, 12, 42, 32],⟨areaIndex (3,5,7),true,(368077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[111, 22, 146, 20, 147, 18, 113],⟨areaIndex (5,7,8),true,(104831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[111, 27, 24, 31, 150, 37, 122],⟨areaIndex (4,7,8),true,(26919/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[110, 4, 148, 32, 152, 43, 11],⟨areaIndex (4,5,7),true,(346221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[110, 121, 150, 24, 149, 57, 20],⟨areaIndex (7,8,9),true,(103061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[110, 119, 151, 153, 24, 141, 28],⟨areaIndex (1,7,8),true,(14487/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[111, 120, 152, 154, 28, 6, 5],⟨areaIndex (3,7,8),true,(80311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[111, 6, 30, 144, 35, 48],⟨areaIndex (2,3,7),true,(110203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[112, 7, 31, 145, 148, 138, 17],⟨areaIndex (2,7,9),true,(6033/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(6033/50000)⟩, ⟨areaIndex (2,3,7),true,(110203/1000000)⟩, ⟨areaIndex (3,7,8),true,(80311/500000)⟩,
   ⟨areaIndex (1,7,8),true,(14487/125000)⟩, ⟨areaIndex (7,8,9),true,(103061/1000000)⟩, ⟨areaIndex (4,5,7),true,(346221/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(26919/200000)⟩, ⟨areaIndex (5,7,8),true,(104831/1000000)⟩, ⟨areaIndex (3,5,7),true,(368077/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(126299/1000000)⟩, ⟨areaIndex (2,7,9),true,(119223/1000000)⟩, ⟨areaIndex (2,3,4),false,(60941/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[82, 126, 33, 19, 169, 24, 168],⟨areaIndex (0,1,8),true,(140141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[21, 3, 134, 2, 84, 22, 156],⟨areaIndex (0,5,7),true,(83709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[112, 7, 38, 139, 141, 130, 43],⟨areaIndex (3,7,9),true,(2389/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[113, 126, 36, 47, 19, 18],⟨areaIndex (2,8,9),false,(21087/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[114, 127, 37, 48, 15, 16],⟨areaIndex (3,4,8),false,(127687/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[115, 128, 38, 49, 144, 133, 46],⟨areaIndex (3,8,9),true,(18041/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[60, 12, 139, 143, 55, 39],⟨areaIndex (2,5,7),true,(3887/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[61, 13, 140, 144, 18, 2],⟨areaIndex (3,4,7),false,(252157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[4, 12, 8, 141, 177, 7, 31],⟨areaIndex (0,1,7),true,(143507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, false⟩,[5, 13, 9, 142, 64, 31],⟨areaIndex (0,2,7),true,(126399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[24, 131, 37, 133, 173, 93, 32],⟨areaIndex (0,2,8),true,(312729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[25, 132, 38, 134, 163, 51, 160],⟨areaIndex (1,2,8),true,(139369/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(139369/1000000)⟩, ⟨areaIndex (0,2,8),true,(312729/1000000)⟩, ⟨areaIndex (0,2,7),true,(126399/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(143507/1000000)⟩, ⟨areaIndex (3,4,7),false,(252157/1000000)⟩, ⟨areaIndex (2,5,7),true,(3887/31250)⟩,
   ⟨areaIndex (3,8,9),true,(18041/100000)⟩, ⟨areaIndex (3,4,8),false,(127687/500000)⟩, ⟨areaIndex (2,8,9),false,(21087/40000)⟩,
   ⟨areaIndex (3,7,9),true,(2389/20000)⟩, ⟨areaIndex (0,5,7),true,(83709/500000)⟩, ⟨areaIndex (0,1,8),true,(140141/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[26, 133, 39, 135, 122, 25],⟨areaIndex (2,4,8),false,(595923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[27, 134, 40, 136, 62, 31],⟨areaIndex (2,5,8),true,(20551/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[28, 135, 41, 137, 30, 29],⟨areaIndex (2,8,9),false,(125111/250000)⟩⟩, .regular ⟨.polynomial 25,[18, 22],⟨areaIndex (1,3,5),true,(727577/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[149, 23],⟨areaIndex (2,3,5),true,(704681/1000000)⟩⟩, .regular ⟨.polynomial 27,[150, 24],⟨areaIndex (2,4,5),true,(704681/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 49, 164],⟨areaIndex (0,1,3),true,(407389/1000000)⟩⟩, .regular ⟨.polynomial 29,[10, 173, 49],⟨areaIndex (0,1,9),true,(332957/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 174, 20],⟨areaIndex (0,2,9),true,(340059/1000000)⟩⟩, .regular ⟨.polynomial 31,[167, 166, 30],⟨areaIndex (1,3,4),true,(312299/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[159, 155, 28],⟨areaIndex (2,4,8),true,(64119/200000)⟩⟩, .regular ⟨.polynomial 33,[16, 23, 48],⟨areaIndex (2,5,9),true,(98441/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(98441/250000)⟩, ⟨areaIndex (2,4,8),true,(64119/200000)⟩, ⟨areaIndex (1,3,4),true,(312299/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(340059/1000000)⟩, ⟨areaIndex (0,1,9),true,(332957/1000000)⟩, ⟨areaIndex (0,1,3),true,(407389/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(704681/1000000)⟩, ⟨areaIndex (2,3,5),true,(704681/1000000)⟩, ⟨areaIndex (1,3,5),true,(727577/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(125111/250000)⟩, ⟨areaIndex (2,5,8),true,(20551/125000)⟩, ⟨areaIndex (2,4,8),false,(595923/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 34,[157, 24, 28],⟨areaIndex (2,8,9),true,(316721/1000000)⟩⟩, .regular ⟨.polynomial 35,[151, 19, 146],⟨areaIndex (3,5,9),true,(36641/100000)⟩⟩,
   .regular ⟨.polynomial 36,[195, 8, 109, 178, 143],⟨areaIndex (1,2,5),true,(40659/250000)⟩⟩, .regular ⟨.polynomial 38,[16, 27, 6, 160, 12],⟨areaIndex (0,2,7),true,(27719/200000)⟩⟩,
   .regular ⟨.polynomial 55,[1, 167, 177, 11, 43],⟨areaIndex (1,2,3),true,(24733/200000)⟩⟩, .regular ⟨.polynomial 2,[171, 5, 168, 11, 111],⟨areaIndex (2,4,9),true,(123667/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[12, 163, 167, 16, 17],⟨areaIndex (2,5,7),true,(13563/100000)⟩⟩, .regular ⟨.polynomial 40,[12, 161, 52, 9, 144],⟨areaIndex (0,3,4),true,(135693/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 40, 178, 15, 145],⟨areaIndex (2,3,7),true,(28039/250000)⟩⟩, .regular ⟨.polynomial 56,[15, 161, 3, 163, 47],⟨areaIndex (2,3,4),true,(125773/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 155, 10, 157, 48],⟨areaIndex (2,5,8),true,(2606/15625)⟩⟩, .regular ⟨.polynomial 43,[181, 40, 180, 43, 27],⟨areaIndex (1,5,7),true,(52689/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(52689/200000)⟩, ⟨areaIndex (2,5,8),true,(2606/15625)⟩, ⟨areaIndex (2,3,4),true,(125773/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(28039/250000)⟩, ⟨areaIndex (0,3,4),true,(135693/1000000)⟩, ⟨areaIndex (2,5,7),true,(13563/100000)⟩,
   ⟨areaIndex (2,4,9),true,(123667/1000000)⟩, ⟨areaIndex (1,2,3),true,(24733/200000)⟩, ⟨areaIndex (0,2,7),true,(27719/200000)⟩,
   ⟨areaIndex (1,2,5),true,(40659/250000)⟩, ⟨areaIndex (3,5,9),true,(36641/100000)⟩, ⟨areaIndex (2,8,9),true,(316721/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 6,[19, 190, 10, 8, 175, 34, 51],⟨areaIndex (0,3,7),true,(50551/250000)⟩⟩, .regular ⟨.polynomial 44,[11, 188, 13, 183, 176, 1, 119],⟨areaIndex (1,7,9),true,(104957/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 3, 167, 121, 195, 21, 148],⟨areaIndex (0,3,8),true,(64721/500000)⟩⟩, .regular ⟨.polynomial 46,[1, 28, 193, 27, 19, 172, 24],⟨areaIndex (0,1,7),true,(76681/500000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 17, 16, 169, 179, 163, 122],⟨areaIndex (4,8,9),true,(5607/31250)⟩⟩, .regular ⟨.polynomial 48,[19, 48, 186, 167, 187, 164, 33],⟨areaIndex (1,5,8),true,(99217/500000)⟩⟩,
   .regular ⟨.polynomial 57,[179, 163, 175, 59, 19, 67, 57],⟨areaIndex (4,7,8),true,(135943/1000000)⟩⟩, .regular ⟨.polynomial 58,[14, 50, 27, 176, 16, 45, 125],⟨areaIndex (1,7,8),true,(117697/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[27, 198, 65, 44, 127, 41, 162],⟨areaIndex (5,7,9),true,(38651/250000)⟩⟩, .regular ⟨.polynomial 14,[5, 8, 191],⟨areaIndex (0,1,3),true,(224283/500000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 200, 8],⟨areaIndex (0,1,9),true,(351319/1000000)⟩⟩, .regular ⟨.polynomial 51,[19, 201, 47],⟨areaIndex (0,2,9),true,(70451/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(70451/200000)⟩, ⟨areaIndex (0,1,9),true,(351319/1000000)⟩, ⟨areaIndex (0,1,3),true,(224283/500000)⟩,
   ⟨areaIndex (5,7,9),true,(38651/250000)⟩, ⟨areaIndex (1,7,8),true,(117697/1000000)⟩, ⟨areaIndex (4,7,8),true,(135943/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(99217/500000)⟩, ⟨areaIndex (4,8,9),true,(5607/31250)⟩, ⟨areaIndex (0,1,7),true,(76681/500000)⟩,
   ⟨areaIndex (0,3,8),true,(64721/500000)⟩, ⟨areaIndex (1,7,9),true,(104957/1000000)⟩, ⟨areaIndex (0,3,7),true,(50551/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 15,[9, 203, 174],⟨areaIndex (0,3,5),true,(157721/500000)⟩⟩, .regular ⟨.polynomial 59,[195, 5, 51],⟨areaIndex (1,3,8),true,(371319/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 12, 5],⟨areaIndex (1,5,9),true,(261503/500000)⟩⟩, .regular ⟨.polynomial 52,[133, 16, 177],⟨areaIndex (2,3,8),false,(40451/62500)⟩⟩,
   .regular ⟨.polynomial 53,[19, 185, 54],⟨areaIndex (2,3,8),true,(182889/500000)⟩⟩, .regular ⟨.polynomial 61,[190, 186, 10],⟨areaIndex (2,4,8),true,(321943/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 54, 9],⟨areaIndex (2,5,9),true,(205447/500000)⟩⟩, .regular ⟨.polynomial 19,[178, 14, 176],⟨areaIndex (4,5,9),true,(22839/62500)⟩⟩,
   .regular ⟨.polynomial 20,[38],⟨areaIndex (2,4,9),false,(295319/1000000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,5,9),false,(39661/62500)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(294553/500000)⟩⟩, .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [34, 46] ⟨areaIndex (2,4,9),true,(132223/1000000)⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(132223/1000000)⟩, ⟨areaIndex (4,5,9),false,(294553/500000)⟩, ⟨areaIndex (2,5,9),false,(39661/62500)⟩,
   ⟨areaIndex (2,4,9),false,(295319/1000000)⟩, ⟨areaIndex (4,5,9),true,(22839/62500)⟩, ⟨areaIndex (2,5,9),true,(205447/500000)⟩,
   ⟨areaIndex (2,4,8),true,(321943/1000000)⟩, ⟨areaIndex (2,3,8),true,(182889/500000)⟩, ⟨areaIndex (2,3,8),false,(40451/62500)⟩,
   ⟨areaIndex (1,5,9),true,(261503/500000)⟩, ⟨areaIndex (1,3,8),true,(371319/1000000)⟩, ⟨areaIndex (0,3,5),true,(157721/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 23,[43],⟨areaIndex (3,4,5),false,(295319/1000000)⟩⟩, .regular ⟨.polynomial 24,[27],⟨areaIndex (2,4,5),false,(874227/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[44],⟨areaIndex (2,3,4),false,(295319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[183, 209, 26, 23, 15, 212, 202],⟨areaIndex (2,7,9),true,(122571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[183, 26, 218, 24, 15, 48, 38],⟨areaIndex (3,5,7),true,(191151/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[184, 27, 219, 25, 26, 15, 59],⟨areaIndex (3,7,8),true,(2167/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[185, 28, 220, 26, 221, 24, 187],⟨areaIndex (5,7,8),true,(107207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[185, 34, 30, 39, 224, 13, 196],⟨areaIndex (4,7,8),true,(145573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[184, 4, 222, 40, 226, 50, 12],⟨areaIndex (4,5,7),true,(353361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[184, 195, 224, 30, 223, 66, 24],⟨areaIndex (7,8,9),true,(52427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[183, 5, 34, 216, 183],⟨areaIndex (1,5,7),false,(514869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[184, 6, 35, 217, 42, 54],⟨areaIndex (2,3,7),true,(28483/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(28483/250000)⟩, ⟨areaIndex (1,5,7),false,(514869/1000000)⟩, ⟨areaIndex (7,8,9),true,(52427/500000)⟩,
   ⟨areaIndex (4,5,7),true,(353361/1000000)⟩, ⟨areaIndex (4,7,8),true,(145573/1000000)⟩, ⟨areaIndex (5,7,8),true,(107207/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(2167/12500)⟩, ⟨areaIndex (3,5,7),true,(191151/500000)⟩, ⟨areaIndex (2,7,9),true,(122571/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(295319/1000000)⟩, ⟨areaIndex (2,4,5),false,(874227/1000000)⟩, ⟨areaIndex (3,4,5),false,(295319/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[185, 7, 36, 218, 221, 211, 17],⟨areaIndex (2,7,9),true,(122857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[186, 8, 37, 219, 51, 203],⟨areaIndex (3,4,7),true,(4041/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[156, 200, 39, 21, 243, 28, 242],⟨areaIndex (0,1,8),true,(158383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[157, 201, 40, 22, 46, 188],⟨areaIndex (1,3,8),false,(138777/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[24, 10, 209, 4, 159, 27, 231],⟨areaIndex (0,5,7),true,(2731/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 8, 46, 214, 216, 205, 51],⟨areaIndex (3,7,9),true,(24417/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[16, 201, 43, 24, 15, 17],⟨areaIndex (3,4,8),false,(238979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[17, 202, 44, 25, 218, 207, 53],⟨areaIndex (3,8,9),true,(96843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[67, 12, 213, 217, 62, 45],⟨areaIndex (2,5,7),true,(136001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[68, 13, 214, 218, 18, 2],⟨areaIndex (3,4,7),false,(240439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[67, 12, 9, 215, 251, 7, 35],⟨areaIndex (0,1,7),true,(31411/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, false⟩,[68, 13, 10, 216, 72, 35],⟨areaIndex (0,2,7),true,(28447/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(28447/200000)⟩, ⟨areaIndex (0,1,7),true,(31411/200000)⟩, ⟨areaIndex (3,4,7),false,(240439/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(136001/1000000)⟩, ⟨areaIndex (3,8,9),true,(96843/500000)⟩, ⟨areaIndex (3,4,8),false,(238979/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(24417/200000)⟩, ⟨areaIndex (0,5,7),true,(2731/15625)⟩, ⟨areaIndex (1,3,8),false,(138777/200000)⟩,
   ⟨areaIndex (0,1,8),true,(158383/1000000)⟩, ⟨areaIndex (3,4,7),true,(4041/31250)⟩, ⟨areaIndex (2,7,9),true,(122857/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[25, 205, 43, 207, 247, 167, 36],⟨areaIndex (0,2,8),true,(159351/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[26, 206, 44, 208, 237, 58, 234],⟨areaIndex (1,2,8),true,(35893/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[27, 207, 45, 209, 24, 26],⟨areaIndex (2,4,8),false,(144333/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[28, 208, 46, 210, 30, 29],⟨areaIndex (2,8,9),false,(480841/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[221, 21],⟨areaIndex (2,3,5),true,(707057/1000000)⟩⟩, .regular ⟨.polynomial 27,[222, 22],⟨areaIndex (2,4,5),true,(707057/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 53, 236],⟨areaIndex (0,1,3),true,(452259/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 245, 53],⟨areaIndex (0,1,9),true,(88753/250000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 246, 19],⟨areaIndex (0,2,9),true,(89523/250000)⟩⟩, .regular ⟨.polynomial 31,[239, 238, 19],⟨areaIndex (1,3,4),true,(19707/62500)⟩⟩,
   .regular ⟨.polynomial 62,[240, 58, 29],⟨areaIndex (1,3,5),true,(738747/1000000)⟩⟩, .regular ⟨.polynomial 32,[232, 228, 27],⟨areaIndex (2,4,8),true,(331573/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(331573/1000000)⟩, ⟨areaIndex (1,3,5),true,(738747/1000000)⟩, ⟨areaIndex (1,3,4),true,(19707/62500)⟩,
   ⟨areaIndex (0,2,9),true,(89523/250000)⟩, ⟨areaIndex (0,1,9),true,(88753/250000)⟩, ⟨areaIndex (0,1,3),true,(452259/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(707057/1000000)⟩, ⟨areaIndex (2,3,5),true,(707057/1000000)⟩, ⟨areaIndex (2,8,9),false,(480841/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(144333/250000)⟩, ⟨areaIndex (1,2,8),true,(35893/250000)⟩, ⟨areaIndex (0,2,8),true,(159351/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 33,[15, 23, 51],⟨areaIndex (2,5,9),true,(206731/500000)⟩⟩, .regular ⟨.polynomial 34,[230, 24, 27],⟨areaIndex (2,8,9),true,(320711/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[224, 18, 219],⟨areaIndex (3,5,9),true,(189843/500000)⟩⟩, .regular ⟨.polynomial 36,[268, 9, 182, 251, 216],⟨areaIndex (1,2,5),true,(81443/500000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 27, 7, 233, 12],⟨areaIndex (0,2,7),true,(4709/31250)⟩⟩, .regular ⟨.polynomial 55,[1, 240, 250, 12, 43],⟨areaIndex (1,2,3),true,(63747/500000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 232, 53, 8, 215],⟨areaIndex (0,3,4),true,(142927/1000000)⟩⟩, .regular ⟨.polynomial 41,[1, 38, 249, 14, 216],⟨areaIndex (2,3,7),true,(57817/500000)⟩⟩,
   .regular ⟨.polynomial 56,[14, 232, 44, 234, 45],⟨areaIndex (2,3,4),true,(66247/500000)⟩⟩, .regular ⟨.polynomial 42,[15, 226, 8, 228, 46],⟨areaIndex (2,5,8),true,(44223/250000)⟩⟩,
   .regular ⟨.polynomial 43,[252, 37, 251, 41, 24],⟨areaIndex (1,5,7),true,(71137/250000)⟩⟩, .regular ⟨.polynomial 43,[253, 38, 252, 42, 36],⟨areaIndex (3,4,7),true,(132881/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(132881/1000000)⟩, ⟨areaIndex (1,5,7),true,(71137/250000)⟩, ⟨areaIndex (2,5,8),true,(44223/250000)⟩,
   ⟨areaIndex (2,3,4),true,(66247/500000)⟩, ⟨areaIndex (2,3,7),true,(57817/500000)⟩, ⟨areaIndex (0,3,4),true,(142927/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(63747/500000)⟩, ⟨areaIndex (0,2,7),true,(4709/31250)⟩, ⟨areaIndex (1,2,5),true,(81443/500000)⟩,
   ⟨areaIndex (3,5,9),true,(189843/500000)⟩, ⟨areaIndex (2,8,9),true,(320711/1000000)⟩, ⟨areaIndex (2,5,9),true,(206731/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 6,[19, 262, 9, 7, 247, 31, 50],⟨areaIndex (0,3,7),true,(109699/500000)⟩⟩, .regular ⟨.polynomial 63,[42, 7, 242, 14, 3, 255, 33],⟨areaIndex (2,5,7),true,(142419/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 261, 13, 256, 249, 3, 192],⟨areaIndex (1,7,9),true,(55251/500000)⟩⟩, .regular ⟨.polynomial 64,[8, 1, 3, 194, 2, 21, 193],⟨areaIndex (0,4,7),true,(4687/20000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 6, 241, 195, 269, 23, 50],⟨areaIndex (0,3,8),true,(16727/125000)⟩⟩, .regular ⟨.polynomial 46,[2, 28, 267, 27, 21, 246, 25],⟨areaIndex (0,1,7),true,(21209/125000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 18, 17, 243, 253, 237, 196],⟨areaIndex (4,8,9),true,(47683/250000)⟩⟩, .regular ⟨.polynomial 48,[21, 48, 260, 241, 261, 238, 33],⟨areaIndex (1,5,8),true,(106267/500000)⟩⟩,
   .regular ⟨.polynomial 65,[267, 237, 249, 65, 30, 71, 58],⟨areaIndex (1,7,8),true,(125257/1000000)⟩⟩, .regular ⟨.polynomial 57,[254, 238, 250, 61, 21, 72, 59],⟨areaIndex (4,7,8),true,(73983/500000)⟩⟩,
   .regular ⟨.polynomial 49,[29, 272, 69, 45, 201, 40, 236],⟨areaIndex (5,7,9),true,(39343/250000)⟩⟩, .regular ⟨.polynomial 14,[5, 10, 265],⟨areaIndex (0,1,3),true,(48207/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(48207/100000)⟩, ⟨areaIndex (5,7,9),true,(39343/250000)⟩, ⟨areaIndex (4,7,8),true,(73983/500000)⟩,
   ⟨areaIndex (1,7,8),true,(125257/1000000)⟩, ⟨areaIndex (1,5,8),true,(106267/500000)⟩, ⟨areaIndex (4,8,9),true,(47683/250000)⟩,
   ⟨areaIndex (0,1,7),true,(21209/125000)⟩, ⟨areaIndex (0,3,8),true,(16727/125000)⟩, ⟨areaIndex (0,4,7),true,(4687/20000)⟩,
   ⟨areaIndex (1,7,9),true,(55251/500000)⟩, ⟨areaIndex (2,5,7),true,(142419/1000000)⟩, ⟨areaIndex (0,3,7),true,(109699/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 50,[6, 274, 9],⟨areaIndex (0,1,9),true,(186587/500000)⟩⟩, .regular ⟨.polynomial 66,[20, 9, 258],⟨areaIndex (0,2,4),true,(239019/500000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 276, 49],⟨areaIndex (0,2,9),true,(73309/200000)⟩⟩, .regular ⟨.polynomial 15,[10, 278, 249],⟨areaIndex (0,3,5),true,(39977/125000)⟩⟩,
   .regular ⟨.polynomial 67,[270, 269, 16],⟨areaIndex (1,3,4),true,(318881/1000000)⟩⟩, .regular ⟨.polynomial 68,[271, 18, 60],⟨areaIndex (1,3,5),true,(15197/20000)⟩⟩,
   .regular ⟨.polynomial 59,[272, 9, 60],⟨areaIndex (1,3,8),true,(391617/1000000)⟩⟩, .regular ⟨.polynomial 60,[20, 16, 8],⟨areaIndex (1,5,9),true,(276211/500000)⟩⟩,
   .regular ⟨.polynomial 52,[210, 22, 254],⟨areaIndex (2,3,8),false,(159277/250000)⟩⟩, .regular ⟨.polynomial 53,[25, 262, 63],⟨areaIndex (2,3,8),true,(190997/500000)⟩⟩,
   .regular ⟨.polynomial 61,[267, 263, 12],⟨areaIndex (2,4,8),true,(166983/500000)⟩⟩, .regular ⟨.polynomial 17,[21, 58, 12],⟨areaIndex (2,5,9),true,(52831/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(52831/125000)⟩, ⟨areaIndex (2,4,8),true,(166983/500000)⟩, ⟨areaIndex (2,3,8),true,(190997/500000)⟩,
   ⟨areaIndex (2,3,8),false,(159277/250000)⟩, ⟨areaIndex (1,5,9),true,(276211/500000)⟩, ⟨areaIndex (1,3,8),true,(391617/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(15197/20000)⟩, ⟨areaIndex (1,3,4),true,(318881/1000000)⟩, ⟨areaIndex (0,3,5),true,(39977/125000)⟩,
   ⟨areaIndex (0,2,9),true,(73309/200000)⟩, ⟨areaIndex (0,2,4),true,(239019/500000)⟩, ⟨areaIndex (0,1,9),true,(186587/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 19,[255, 17, 253],⟨areaIndex (4,5,9),true,(94183/250000)⟩⟩, .regular ⟨.polynomial 20,[43],⟨areaIndex (2,4,9),false,(292943/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,5,9),false,(155817/250000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(72169/125000)⟩⟩,
   .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [38, 49] ⟨areaIndex (2,4,9),true,(139717/1000000)⟩, .regular ⟨.polynomial 23,[48],⟨areaIndex (3,4,5),false,(292943/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[33],⟨areaIndex (2,4,5),false,(433753/500000)⟩⟩, .regular ⟨.polynomial 24,[49],⟨areaIndex (2,3,4),false,(292943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[260, 286, 31, 26, 17, 289, 279],⟨areaIndex (2,7,9),true,(124201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[260, 30, 295, 27, 17, 15, 42],⟨areaIndex (3,5,7),true,(393829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[261, 31, 296, 28, 29, 15, 62],⟨areaIndex (3,7,8),true,(183273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[262, 32, 297, 29, 298, 27, 264],⟨areaIndex (5,7,8),true,(109107/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(109107/1000000)⟩, ⟨areaIndex (3,7,8),true,(183273/1000000)⟩, ⟨areaIndex (3,5,7),true,(393829/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(124201/1000000)⟩, ⟨areaIndex (2,3,4),false,(292943/1000000)⟩, ⟨areaIndex (2,4,5),false,(433753/500000)⟩,
   ⟨areaIndex (3,4,5),false,(292943/1000000)⟩, ⟨areaIndex (2,4,9),true,(139717/1000000)⟩, ⟨areaIndex (4,5,9),false,(72169/125000)⟩,
   ⟨areaIndex (2,5,9),false,(155817/250000)⟩, ⟨areaIndex (2,4,9),false,(292943/1000000)⟩, ⟨areaIndex (4,5,9),true,(94183/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[262, 40, 35, 43, 301, 13, 273],⟨areaIndex (4,7,8),true,(1913/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[261, 4, 299, 44, 303, 55, 12],⟨areaIndex (4,5,7),true,(89411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[261, 272, 301, 33, 300, 68, 27],⟨areaIndex (7,8,9),true,(5293/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[260, 5, 40, 293, 260],⟨areaIndex (1,5,7),false,(251671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[261, 6, 41, 294, 46, 59],⟨areaIndex (2,3,7),true,(58559/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[262, 7, 42, 295, 24, 279],⟨areaIndex (3,4,7),true,(67783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[232, 276, 44, 20, 48, 263],⟨areaIndex (1,3,8),false,(341229/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[22, 8, 284, 2, 234, 27, 306],⟨areaIndex (0,5,7),true,(89807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 6, 42, 289, 291, 280, 53],⟨areaIndex (3,7,9),true,(123733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[14, 276, 47, 22, 13, 15],⟨areaIndex (3,4,8),false,(23321/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[15, 277, 48, 23, 293, 282, 55],⟨areaIndex (3,8,9),true,(101683/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[68, 10, 288, 292, 15, 1],⟨areaIndex (3,4,7),false,(59033/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(59033/250000)⟩, ⟨areaIndex (3,8,9),true,(101683/500000)⟩, ⟨areaIndex (3,4,8),false,(23321/100000)⟩,
   ⟨areaIndex (3,7,9),true,(123733/1000000)⟩, ⟨areaIndex (0,5,7),true,(89807/500000)⟩, ⟨areaIndex (1,3,8),false,(341229/500000)⟩,
   ⟨areaIndex (3,4,7),true,(67783/500000)⟩, ⟨areaIndex (2,3,7),true,(58559/500000)⟩, ⟨areaIndex (1,5,7),false,(251671/500000)⟩,
   ⟨areaIndex (7,8,9),true,(5293/50000)⟩, ⟨areaIndex (4,5,7),true,(89411/250000)⟩, ⟨areaIndex (4,7,8),true,(1913/12500)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,2, false⟩,[68, 9, 15, 289, 71, 33],⟨areaIndex (0,2,7),true,(76607/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[21, 278, 42, 280, 35, 240, 34],⟨areaIndex (0,2,8),true,(162581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[22, 279, 43, 281, 310, 58, 307],⟨areaIndex (1,2,8),true,(2282/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[23, 280, 44, 282, 20, 22],⟨areaIndex (2,4,8),false,(22621/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[24, 281, 45, 283, 26, 25],⟨areaIndex (2,8,9),false,(14677/31250)⟩⟩, .regular ⟨.polynomial 26,[294, 17],⟨areaIndex (2,3,5),true,(708957/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[295, 18],⟨areaIndex (2,4,5),true,(708957/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 317, 22],⟨areaIndex (0,2,9),true,(74083/200000)⟩⟩,
   .regular ⟨.polynomial 31,[310, 309, 14],⟨areaIndex (1,3,4),true,(160783/500000)⟩⟩, .regular ⟨.polynomial 62,[311, 58, 23],⟨areaIndex (1,3,5),true,(771377/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[17, 299, 23],⟨areaIndex (2,3,8),true,(393391/1000000)⟩⟩, .regular ⟨.polynomial 32,[304, 300, 22],⟨areaIndex (2,4,8),true,(2119/6250)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(2119/6250)⟩, ⟨areaIndex (2,3,8),true,(393391/1000000)⟩, ⟨areaIndex (1,3,5),true,(771377/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(160783/500000)⟩, ⟨areaIndex (0,2,9),true,(74083/200000)⟩, ⟨areaIndex (2,4,5),true,(708957/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(708957/1000000)⟩, ⟨areaIndex (2,8,9),false,(14677/31250)⟩, ⟨areaIndex (2,4,8),false,(22621/40000)⟩,
   ⟨areaIndex (1,2,8),true,(2282/15625)⟩, ⟨areaIndex (0,2,8),true,(162581/500000)⟩, ⟨areaIndex (0,2,7),true,(76607/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 33,[58, 27, 49],⟨areaIndex (2,5,9),true,(52999/125000)⟩⟩, .regular ⟨.polynomial 35,[295, 14, 290],⟨areaIndex (3,5,9),true,(194683/500000)⟩⟩,
   .regular ⟨.polynomial 36,[339, 7, 253, 322, 287],⟨areaIndex (1,2,5),true,(163087/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 30, 7, 304, 10],⟨areaIndex (0,2,7),true,(31867/200000)⟩⟩,
   .regular ⟨.polynomial 39,[324, 311, 321, 67, 38],⟨areaIndex (1,2,3),true,(32659/250000)⟩⟩, .regular ⟨.polynomial 40,[53, 303, 49, 8, 286],⟨areaIndex (0,3,4),true,(7457/50000)⟩⟩,
   .regular ⟨.polynomial 41,[1, 32, 320, 12, 287],⟨areaIndex (2,3,7),true,(59273/500000)⟩⟩, .regular ⟨.polynomial 56,[12, 303, 38, 305, 39],⟨areaIndex (2,3,4),true,(2136/15625)⟩⟩,
   .regular ⟨.polynomial 42,[13, 297, 7, 299, 40],⟨areaIndex (2,5,8),true,(36499/200000)⟩⟩, .regular ⟨.polynomial 43,[323, 31, 322, 35, 21],⟨areaIndex (1,5,7),true,(59193/200000)⟩⟩,
   .regular ⟨.polynomial 43,[324, 32, 323, 36, 30],⟨areaIndex (3,4,7),true,(27769/200000)⟩⟩, .regular ⟨.polynomial 6,[17, 333, 9, 7, 318, 27, 44],⟨areaIndex (0,3,7),true,(116063/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(116063/500000)⟩, ⟨areaIndex (3,4,7),true,(27769/200000)⟩, ⟨areaIndex (1,5,7),true,(59193/200000)⟩,
   ⟨areaIndex (2,5,8),true,(36499/200000)⟩, ⟨areaIndex (2,3,4),true,(2136/15625)⟩, ⟨areaIndex (2,3,7),true,(59273/500000)⟩,
   ⟨areaIndex (0,3,4),true,(7457/50000)⟩, ⟨areaIndex (1,2,3),true,(32659/250000)⟩, ⟨areaIndex (0,2,7),true,(31867/200000)⟩,
   ⟨areaIndex (1,2,5),true,(163087/1000000)⟩, ⟨areaIndex (3,5,9),true,(194683/500000)⟩, ⟨areaIndex (2,5,9),true,(52999/125000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 63,[36, 7, 313, 14, 3, 326, 29],⟨areaIndex (2,5,7),true,(150871/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 332, 12, 327, 320, 3, 263],⟨areaIndex (1,7,9),true,(22749/200000)⟩⟩,
   .regular ⟨.polynomial 64,[8, 1, 3, 265, 2, 19, 264],⟨areaIndex (0,4,7),true,(248959/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 6, 312, 266, 340, 21, 44],⟨areaIndex (0,3,8),true,(137287/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[2, 26, 338, 25, 63, 317, 23],⟨areaIndex (0,1,7),true,(90781/500000)⟩⟩, .regular ⟨.polynomial 70,[15, 322, 16, 6, 324, 39, 267],⟨areaIndex (4,7,9),true,(283/2000)⟩⟩,
   .regular ⟨.polynomial 47,[16, 18, 17, 315, 325, 309, 268],⟨areaIndex (4,8,9),true,(49639/250000)⟩⟩, .regular ⟨.polynomial 48,[22, 43, 332, 313, 333, 310, 31],⟨areaIndex (1,5,8),true,(110919/500000)⟩⟩,
   .regular ⟨.polynomial 65,[339, 309, 321, 60, 29, 69, 53],⟨areaIndex (1,7,8),true,(66591/500000)⟩⟩, .regular ⟨.polynomial 57,[326, 310, 322, 56, 21, 70, 54],⟨areaIndex (4,7,8),true,(9731/62500)⟩⟩,
   .regular ⟨.polynomial 49,[28, 344, 66, 49, 273, 37, 308],⟨areaIndex (5,7,9),true,(79597/500000)⟩⟩, .regular ⟨.polynomial 71,[24, 345, 7, 50, 33, 38, 309],⟨areaIndex (7,8,9),true,(21321/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(21321/200000)⟩, ⟨areaIndex (5,7,9),true,(79597/500000)⟩, ⟨areaIndex (4,7,8),true,(9731/62500)⟩,
   ⟨areaIndex (1,7,8),true,(66591/500000)⟩, ⟨areaIndex (1,5,8),true,(110919/500000)⟩, ⟨areaIndex (4,8,9),true,(49639/250000)⟩,
   ⟨areaIndex (4,7,9),true,(283/2000)⟩, ⟨areaIndex (0,1,7),true,(90781/500000)⟩, ⟨areaIndex (0,3,8),true,(137287/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(248959/1000000)⟩, ⟨areaIndex (1,7,9),true,(22749/200000)⟩, ⟨areaIndex (2,5,7),true,(150871/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 14,[7, 12, 338],⟨areaIndex (0,1,3),true,(7917/15625)⟩⟩, .regular ⟨.polynomial 50,[8, 347, 11],⟨areaIndex (0,1,9),true,(388307/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[22, 11, 331],⟨areaIndex (0,2,4),true,(250647/500000)⟩⟩, .regular ⟨.polynomial 51,[23, 349, 54],⟨areaIndex (0,2,9),true,(47067/125000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 351, 322],⟨areaIndex (0,3,5),true,(323287/1000000)⟩⟩, .regular ⟨.polynomial 67,[343, 342, 18],⟨areaIndex (1,3,4),true,(64969/200000)⟩⟩,
   .regular ⟨.polynomial 68,[344, 20, 56],⟨areaIndex (1,3,5),true,(391397/500000)⟩⟩, .regular ⟨.polynomial 16,[312, 11, 325],⟨areaIndex (1,3,8),false,(675333/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[346, 11, 57],⟨areaIndex (1,3,8),true,(81891/200000)⟩⟩, .regular ⟨.polynomial 52,[283, 24, 327],⟨areaIndex (2,3,8),false,(126301/200000)⟩⟩,
   .regular ⟨.polynomial 53,[27, 335, 59],⟨areaIndex (2,3,8),true,(394819/1000000)⟩⟩, .regular ⟨.polynomial 61,[340, 336, 13],⟨areaIndex (2,4,8),true,(5339/15625)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(5339/15625)⟩, ⟨areaIndex (2,3,8),true,(394819/1000000)⟩, ⟨areaIndex (2,3,8),false,(126301/200000)⟩,
   ⟨areaIndex (1,3,8),true,(81891/200000)⟩, ⟨areaIndex (1,3,8),false,(675333/1000000)⟩, ⟨areaIndex (1,3,5),true,(391397/500000)⟩,
   ⟨areaIndex (1,3,4),true,(64969/200000)⟩, ⟨areaIndex (0,3,5),true,(323287/1000000)⟩, ⟨areaIndex (0,2,9),true,(47067/125000)⟩,
   ⟨areaIndex (0,2,4),true,(250647/500000)⟩, ⟨areaIndex (0,1,9),true,(388307/1000000)⟩, ⟨areaIndex (0,1,3),true,(7917/15625)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 17,[23, 63, 13],⟨areaIndex (2,5,9),true,(217133/500000)⟩⟩, .regular ⟨.polynomial 72,[338, 64, 13],⟨areaIndex (2,8,9),true,(161903/500000)⟩⟩,
   .regular ⟨.polynomial 19,[329, 19, 327],⟨areaIndex (4,5,9),true,(96139/250000)⟩⟩, .regular ⟨.polynomial 20,[44],⟨areaIndex (2,4,9),false,(291043/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[71],⟨areaIndex (2,4,5),false,(860283/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(153861/250000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (4,5,9),false,(282867/500000)⟩⟩, .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [5, 51] ⟨areaIndex (2,4,9),true,(72401/500000)⟩,
   .regular ⟨.polynomial 23,[50],⟨areaIndex (3,4,5),false,(291043/1000000)⟩⟩, .regular ⟨.polynomial 24,[50],⟨areaIndex (2,3,4),false,(291043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[334, 360, 34, 29, 18, 363, 353],⟨areaIndex (2,7,9),true,(6267/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[334, 33, 369, 30, 18, 16, 45],⟨areaIndex (3,5,7),true,(402589/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(402589/1000000)⟩, ⟨areaIndex (2,7,9),true,(6267/50000)⟩, ⟨areaIndex (2,3,4),false,(291043/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(291043/1000000)⟩, ⟨areaIndex (2,4,9),true,(72401/500000)⟩, ⟨areaIndex (4,5,9),false,(282867/500000)⟩,
   ⟨areaIndex (2,5,9),false,(153861/250000)⟩, ⟨areaIndex (2,4,5),false,(860283/1000000)⟩, ⟨areaIndex (2,4,9),false,(291043/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(96139/250000)⟩, ⟨areaIndex (2,8,9),true,(161903/500000)⟩, ⟨areaIndex (2,5,9),true,(217133/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[335, 34, 370, 31, 32, 15, 61],⟨areaIndex (3,7,8),true,(38269/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[336, 35, 371, 32, 372, 29, 338],⟨areaIndex (5,7,8),true,(2759/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[336, 43, 38, 46, 375, 14, 347],⟨areaIndex (4,7,8),true,(158561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[335, 4, 373, 47, 377, 56, 12],⟨areaIndex (4,5,7),true,(90229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[334, 343, 375, 377, 374, 34, 29],⟨areaIndex (7,8,9),true,(106747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[334, 5, 43, 367, 334],⟨areaIndex (1,5,7),false,(247291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[335, 6, 44, 368, 49, 60],⟨areaIndex (2,3,7),true,(59851/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[336, 7, 45, 369, 25, 353],⟨areaIndex (3,4,7),true,(35203/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[306, 350, 47, 21, 307, 27],⟨areaIndex (0,5,8),true,(18731/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[23, 8, 358, 2, 308, 28, 0],⟨areaIndex (0,5,7),true,(183631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 6, 45, 363, 365, 354, 56],⟨areaIndex (3,7,9),true,(62519/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[18, 350, 50, 23, 13, 14],⟨areaIndex (3,4,8),false,(229303/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(229303/1000000)⟩, ⟨areaIndex (3,7,9),true,(62519/500000)⟩, ⟨areaIndex (0,5,7),true,(183631/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(18731/200000)⟩, ⟨areaIndex (3,4,7),true,(35203/250000)⟩, ⟨areaIndex (2,3,7),true,(59851/500000)⟩,
   ⟨areaIndex (1,5,7),false,(247291/500000)⟩, ⟨areaIndex (7,8,9),true,(106747/1000000)⟩, ⟨areaIndex (4,5,7),true,(90229/250000)⟩,
   ⟨areaIndex (4,7,8),true,(158561/1000000)⟩, ⟨areaIndex (5,7,8),true,(2759/25000)⟩, ⟨areaIndex (3,7,8),true,(38269/200000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[19, 351, 51, 24, 367, 356, 58],⟨areaIndex (3,8,9),true,(210713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[69, 10, 362, 366, 15, 1],⟨areaIndex (3,4,7),false,(233029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, false⟩,[69, 9, 15, 363, 72, 34],⟨areaIndex (0,2,7),true,(32267/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[20, 352, 44, 354, 36, 314, 35],⟨areaIndex (0,2,8),true,(41447/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[21, 353, 45, 355, 384, 61, 381],⟨areaIndex (1,2,8),true,(74087/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[22, 354, 46, 356, 24, 21],⟨areaIndex (2,4,8),false,(553639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[23, 355, 47, 357, 71, 29],⟨areaIndex (2,5,8),true,(46983/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[24, 356, 48, 358, 27, 25],⟨areaIndex (2,8,9),false,(92189/200000)⟩⟩,
   .regular ⟨.polynomial 26,[369, 18],⟨areaIndex (2,3,5),true,(71021/100000)⟩⟩, .regular ⟨.polynomial 27,[370, 19],⟨areaIndex (2,4,5),true,(71021/100000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 392, 23],⟨areaIndex (0,2,9),true,(15187/40000)⟩⟩, .regular ⟨.polynomial 73,[55, 14, 365],⟨areaIndex (0,3,5),true,(161971/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(161971/500000)⟩, ⟨areaIndex (0,2,9),true,(15187/40000)⟩, ⟨areaIndex (2,4,5),true,(71021/100000)⟩,
   ⟨areaIndex (2,3,5),true,(71021/100000)⟩, ⟨areaIndex (2,8,9),false,(92189/200000)⟩, ⟨areaIndex (2,5,8),true,(46983/250000)⟩,
   ⟨areaIndex (2,4,8),false,(553639/1000000)⟩, ⟨areaIndex (1,2,8),true,(74087/500000)⟩, ⟨areaIndex (0,2,8),true,(41447/125000)⟩,
   ⟨areaIndex (0,2,7),true,(32267/200000)⟩, ⟨areaIndex (3,4,7),false,(233029/1000000)⟩, ⟨areaIndex (3,8,9),true,(210713/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 74,[397, 15, 363],⟨areaIndex (0,4,5),true,(55931/200000)⟩⟩, .regular ⟨.polynomial 31,[387, 386, 17],⟨areaIndex (1,3,4),true,(81703/250000)⟩⟩,
   .regular ⟨.polynomial 62,[388, 64, 26],⟨areaIndex (1,3,5),true,(395777/500000)⟩⟩, .regular ⟨.polynomial 69,[20, 376, 26],⟨areaIndex (2,3,8),true,(404047/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[381, 377, 25],⟨areaIndex (2,4,8),true,(344561/1000000)⟩⟩, .regular ⟨.polynomial 33,[64, 30, 54],⟨areaIndex (2,5,9),true,(87081/200000)⟩⟩,
   .regular ⟨.polynomial 35,[372, 17, 367],⟨areaIndex (3,5,9),true,(396713/1000000)⟩⟩, .regular ⟨.polynomial 75,[370, 28, 29],⟨areaIndex (4,5,7),true,(361921/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 33, 9, 381, 12],⟨areaIndex (0,2,7),true,(33353/200000)⟩⟩, .regular ⟨.polynomial 39,[401, 388, 398, 73, 41],⟨areaIndex (1,2,3),true,(66417/500000)⟩⟩,
   .regular ⟨.polynomial 40,[57, 380, 10, 8, 363],⟨areaIndex (0,3,4),true,(38627/250000)⟩⟩, .regular ⟨.polynomial 41,[1, 35, 397, 14, 364],⟨areaIndex (2,3,7),true,(120713/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(120713/1000000)⟩, ⟨areaIndex (0,3,4),true,(38627/250000)⟩, ⟨areaIndex (1,2,3),true,(66417/500000)⟩,
   ⟨areaIndex (0,2,7),true,(33353/200000)⟩, ⟨areaIndex (4,5,7),true,(361921/1000000)⟩, ⟨areaIndex (3,5,9),true,(396713/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(87081/200000)⟩, ⟨areaIndex (2,4,8),true,(344561/1000000)⟩, ⟨areaIndex (2,3,8),true,(404047/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(395777/500000)⟩, ⟨areaIndex (1,3,4),true,(81703/250000)⟩, ⟨areaIndex (0,4,5),true,(55931/200000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 56,[14, 380, 40, 382, 41],⟨areaIndex (2,3,4),true,(140553/1000000)⟩⟩, .regular ⟨.polynomial 76,[336, 379, 13, 18, 335],⟨areaIndex (0,5,8),true,(5983/62500)⟩⟩,
   .regular ⟨.polynomial 42,[16, 375, 8, 377, 43],⟨areaIndex (2,5,8),true,(7533/40000)⟩⟩, .regular ⟨.polynomial 43,[401, 7, 400, 39, 25],⟨areaIndex (1,5,7),true,(305109/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[402, 8, 401, 40, 34],⟨areaIndex (3,4,7),true,(35939/250000)⟩⟩, .regular ⟨.polynomial 77,[403, 38, 402, 40, 27],⟨areaIndex (1,7,8),true,(34911/250000)⟩⟩,
   .regular ⟨.polynomial 6,[21, 412, 11, 9, 397, 32, 48],⟨areaIndex (0,3,7),true,(60641/250000)⟩⟩, .regular ⟨.polynomial 63,[41, 9, 392, 16, 4, 405, 59],⟨areaIndex (2,5,7),true,(78323/500000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 411, 14, 406, 399, 4, 342],⟨areaIndex (1,7,9),true,(58303/500000)⟩⟩, .regular ⟨.polynomial 64,[10, 1, 4, 344, 2, 23, 343],⟨areaIndex (0,4,7),true,(6521/25000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 7, 391, 345, 419, 25, 53],⟨areaIndex (0,3,8),true,(3519/25000)⟩⟩, .regular ⟨.polynomial 46,[2, 31, 417, 30, 69, 396, 27],⟨areaIndex (0,1,7),true,(192119/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(192119/1000000)⟩, ⟨areaIndex (0,3,8),true,(3519/25000)⟩, ⟨areaIndex (0,4,7),true,(6521/25000)⟩,
   ⟨areaIndex (1,7,9),true,(58303/500000)⟩, ⟨areaIndex (2,5,7),true,(78323/500000)⟩, ⟨areaIndex (0,3,7),true,(60641/250000)⟩,
   ⟨areaIndex (1,7,8),true,(34911/250000)⟩, ⟨areaIndex (3,4,7),true,(35939/250000)⟩, ⟨areaIndex (1,5,7),true,(305109/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(7533/40000)⟩, ⟨areaIndex (0,5,8),true,(5983/62500)⟩, ⟨areaIndex (2,3,4),true,(140553/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 70,[17, 401, 18, 7, 403, 16, 346],⟨areaIndex (4,7,9),true,(146797/1000000)⟩⟩, .regular ⟨.polynomial 47,[18, 20, 19, 394, 404, 388, 347],⟨areaIndex (4,8,9),true,(25611/125000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 48, 411, 392, 412, 389, 36],⟨areaIndex (1,5,8),true,(45801/200000)⟩⟩, .regular ⟨.polynomial 57,[404, 388, 400, 60, 22, 76, 57],⟨areaIndex (4,7,8),true,(161289/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[24, 422, 5, 53, 36, 41, 386],⟨areaIndex (7,8,9),true,(21959/200000)⟩⟩, .regular ⟨.polynomial 78,[31, 423, 28, 54, 352, 4, 386],⟨areaIndex (5,7,9),true,(8057/50000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 11, 416],⟨areaIndex (0,1,3),true,(527683/1000000)⟩⟩, .regular ⟨.polynomial 66,[22, 9, 408],⟨areaIndex (0,2,4),true,(104121/200000)⟩⟩,
   .regular ⟨.polynomial 51,[23, 426, 57],⟨areaIndex (0,2,9),true,(77021/200000)⟩⟩, .regular ⟨.polynomial 15,[10, 19, 399],⟨areaIndex (0,3,5),true,(20593/62500)⟩⟩,
   .regular ⟨.polynomial 79,[431, 20, 397],⟨areaIndex (0,4,5),true,(4402/15625)⟩⟩, .regular ⟨.polynomial 67,[421, 420, 18],⟨areaIndex (1,3,4),true,(82439/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(82439/250000)⟩, ⟨areaIndex (0,4,5),true,(4402/15625)⟩, ⟨areaIndex (0,3,5),true,(20593/62500)⟩,
   ⟨areaIndex (0,2,9),true,(77021/200000)⟩, ⟨areaIndex (0,2,4),true,(104121/200000)⟩, ⟨areaIndex (0,1,3),true,(527683/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(8057/50000)⟩, ⟨areaIndex (7,8,9),true,(21959/200000)⟩, ⟨areaIndex (4,7,8),true,(161289/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(45801/200000)⟩, ⟨areaIndex (4,8,9),true,(25611/125000)⟩, ⟨areaIndex (4,7,9),true,(146797/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 68,[422, 20, 60],⟨areaIndex (1,3,5),true,(400349/500000)⟩⟩, .regular ⟨.polynomial 16,[390, 10, 403],⟨areaIndex (1,3,8),false,(334083/500000)⟩⟩,
   .regular ⟨.polynomial 59,[424, 20, 61],⟨areaIndex (1,3,8),true,(423989/1000000)⟩⟩, .regular ⟨.polynomial 52,[361, 24, 405],⟨areaIndex (2,3,8),false,(25027/40000)⟩⟩,
   .regular ⟨.polynomial 53,[28, 413, 63],⟨areaIndex (2,3,8),true,(202529/500000)⟩⟩, .regular ⟨.polynomial 61,[418, 414, 13],⟨areaIndex (2,4,8),true,(347289/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 67, 12],⟨areaIndex (2,5,9),true,(221563/500000)⟩⟩, .regular ⟨.polynomial 72,[416, 68, 14],⟨areaIndex (2,8,9),true,(65627/200000)⟩⟩,
   .regular ⟨.polynomial 19,[407, 18, 405],⟨areaIndex (4,5,9),true,(48861/125000)⟩⟩, .regular ⟨.polynomial 20,[47],⟨areaIndex (2,4,9),false,(28979/100000)⟩⟩,
   .regular ⟨.polynomial 20,[74],⟨areaIndex (2,4,5),false,(427599/500000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(76139/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(76139/125000)⟩, ⟨areaIndex (2,4,5),false,(427599/500000)⟩, ⟨areaIndex (2,4,9),false,(28979/100000)⟩,
   ⟨areaIndex (4,5,9),true,(48861/125000)⟩, ⟨areaIndex (2,8,9),true,(65627/200000)⟩, ⟨areaIndex (2,5,9),true,(221563/500000)⟩,
   ⟨areaIndex (2,4,8),true,(347289/1000000)⟩, ⟨areaIndex (2,3,8),true,(202529/500000)⟩, ⟨areaIndex (2,3,8),false,(25027/40000)⟩,
   ⟨areaIndex (1,3,8),true,(423989/1000000)⟩, ⟨areaIndex (1,3,8),false,(334083/500000)⟩, ⟨areaIndex (1,3,5),true,(400349/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 21,[5],⟨areaIndex (4,5,9),false,(278437/500000)⟩⟩, .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [5, 55] ⟨areaIndex (2,4,9),true,(150551/1000000)⟩,
   .regular ⟨.polynomial 22,[15],⟨areaIndex (0,2,5),true,(4402/15625)⟩⟩, .regular ⟨.polynomial 23,[54],⟨areaIndex (3,4,5),false,(28979/100000)⟩⟩,
   .regular ⟨.polynomial 24,[54],⟨areaIndex (2,3,4),false,(28979/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[413, 439, 34, 29, 20, 442, 432],⟨areaIndex (2,7,9),true,(63159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[413, 33, 448, 30, 20, 17, 47],⟨areaIndex (3,5,7),true,(25731/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[414, 34, 449, 31, 32, 16, 66],⟨areaIndex (3,7,8),true,(198397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[415, 35, 450, 32, 42, 29, 417],⟨areaIndex (5,7,8),true,(111787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[415, 45, 38, 48, 454, 15, 426],⟨areaIndex (4,7,8),true,(163049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[414, 4, 452, 49, 23, 60, 13],⟨areaIndex (4,5,7),true,(91361/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[412, 4, 43, 445, 412],⟨areaIndex (1,5,7),false,(19419/40000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(19419/40000)⟩, ⟨areaIndex (4,5,7),true,(91361/250000)⟩, ⟨areaIndex (4,7,8),true,(163049/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(111787/1000000)⟩, ⟨areaIndex (3,7,8),true,(198397/1000000)⟩, ⟨areaIndex (3,5,7),true,(25731/62500)⟩,
   ⟨areaIndex (2,7,9),true,(63159/500000)⟩, ⟨areaIndex (2,3,4),false,(28979/100000)⟩, ⟨areaIndex (3,4,5),false,(28979/100000)⟩,
   ⟨areaIndex (0,2,5),true,(4402/15625)⟩, ⟨areaIndex (2,4,9),true,(150551/1000000)⟩, ⟨areaIndex (4,5,9),false,(278437/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[413, 5, 44, 446, 50, 63],⟨areaIndex (2,3,7),true,(24387/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[414, 6, 45, 447, 25, 431],⟨areaIndex (3,4,7),true,(145841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[384, 428, 47, 21, 11, 28],⟨areaIndex (0,5,8),true,(973/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[23, 7, 436, 2, 12, 29, 0],⟨areaIndex (0,5,7),true,(190293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 5, 44, 441, 443, 432, 57],⟨areaIndex (3,7,9),true,(126027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[18, 428, 50, 23, 12, 13],⟨areaIndex (3,4,8),false,(9039/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[19, 429, 51, 24, 445, 434, 59],⟨areaIndex (3,8,9),true,(43267/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[73, 9, 440, 444, 14, 1],⟨areaIndex (3,4,7),false,(28799/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, false⟩,[72, 39, 14, 441, 76, 35],⟨areaIndex (0,2,7),true,(42141/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[20, 430, 43, 432, 37, 18, 36],⟨areaIndex (0,2,8),true,(67777/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[21, 431, 44, 433, 23, 20],⟨areaIndex (2,4,8),false,(272207/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[22, 432, 45, 434, 73, 28],⟨areaIndex (2,5,8),true,(192611/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(192611/1000000)⟩, ⟨areaIndex (2,4,8),false,(272207/500000)⟩, ⟨areaIndex (0,2,8),true,(67777/200000)⟩,
   ⟨areaIndex (0,2,7),true,(42141/250000)⟩, ⟨areaIndex (3,4,7),false,(28799/125000)⟩, ⟨areaIndex (3,8,9),true,(43267/200000)⟩,
   ⟨areaIndex (3,4,8),false,(9039/40000)⟩, ⟨areaIndex (3,7,9),true,(126027/1000000)⟩, ⟨areaIndex (0,5,7),true,(190293/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(973/10000)⟩, ⟨areaIndex (3,4,7),true,(145841/1000000)⟩, ⟨areaIndex (2,3,7),true,(24387/200000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[23, 433, 46, 435, 26, 24],⟨areaIndex (2,8,9),false,(454061/1000000)⟩⟩, .regular ⟨.polynomial 26,[446, 16],⟨areaIndex (2,3,5),true,(711637/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[447, 17],⟨areaIndex (2,4,5),true,(711637/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 469, 21],⟨areaIndex (0,2,9),true,(193941/500000)⟩⟩,
   .regular ⟨.polynomial 73,[53, 13, 442],⟨areaIndex (0,3,5),true,(16553/50000)⟩⟩, .regular ⟨.polynomial 74,[474, 14, 440],⟨areaIndex (0,4,5),true,(2833/10000)⟩⟩,
   .regular ⟨.polynomial 31,[464, 463, 16],⟨areaIndex (1,3,4),true,(331841/1000000)⟩⟩, .regular ⟨.polynomial 62,[465, 63, 24],⟨areaIndex (1,3,5),true,(161961/200000)⟩⟩,
   .regular ⟨.polynomial 69,[19, 453, 24],⟨areaIndex (2,3,8),true,(103333/250000)⟩⟩, .regular ⟨.polynomial 32,[458, 454, 23],⟨areaIndex (2,4,8),true,(349049/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[62, 28, 52],⟨areaIndex (2,5,9),true,(55513/125000)⟩⟩, .regular ⟨.polynomial 35,[449, 16, 444],⟨areaIndex (3,5,9),true,(80467/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(80467/200000)⟩, ⟨areaIndex (2,5,9),true,(55513/125000)⟩, ⟨areaIndex (2,4,8),true,(349049/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(103333/250000)⟩, ⟨areaIndex (1,3,5),true,(161961/200000)⟩, ⟨areaIndex (1,3,4),true,(331841/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(2833/10000)⟩, ⟨areaIndex (0,3,5),true,(16553/50000)⟩, ⟨areaIndex (0,2,9),true,(193941/500000)⟩,
   ⟨areaIndex (2,4,5),true,(711637/1000000)⟩, ⟨areaIndex (2,3,5),true,(711637/1000000)⟩, ⟨areaIndex (2,8,9),false,(454061/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 75,[447, 26, 27],⟨areaIndex (4,5,7),true,(91959/250000)⟩⟩, .regular ⟨.polynomial 38,[15, 31, 9, 458, 12],⟨areaIndex (0,2,7),true,(173721/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[478, 465, 475, 73, 40],⟨areaIndex (1,2,3),true,(134643/1000000)⟩⟩, .regular ⟨.polynomial 40,[56, 457, 10, 8, 440],⟨areaIndex (0,3,4),true,(160511/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[1, 33, 474, 14, 441],⟨areaIndex (2,3,7),true,(122821/1000000)⟩⟩, .regular ⟨.polynomial 56,[14, 457, 39, 459, 40],⟨areaIndex (2,3,4),true,(35997/250000)⟩⟩,
   .regular ⟨.polynomial 76,[39, 456, 13, 18, 412],⟨areaIndex (0,5,8),true,(99191/1000000)⟩⟩, .regular ⟨.polynomial 80,[413, 42, 8, 461, 16],⟨areaIndex (3,5,9),false,(651713/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 453, 9, 455, 43],⟨areaIndex (2,5,8),true,(48253/250000)⟩⟩, .regular ⟨.polynomial 81,[74, 478, 71, 479, 25],⟨areaIndex (0,1,7),true,(203203/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[480, 9, 479, 39, 26],⟨areaIndex (1,5,7),true,(62933/200000)⟩⟩, .regular ⟨.polynomial 43,[481, 10, 480, 40, 35],⟨areaIndex (3,4,7),true,(149331/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(149331/1000000)⟩, ⟨areaIndex (1,5,7),true,(62933/200000)⟩, ⟨areaIndex (0,1,7),true,(203203/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(48253/250000)⟩, ⟨areaIndex (3,5,9),false,(651713/1000000)⟩, ⟨areaIndex (0,5,8),true,(99191/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(35997/250000)⟩, ⟨areaIndex (2,3,7),true,(122821/1000000)⟩, ⟨areaIndex (0,3,4),true,(160511/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(134643/1000000)⟩, ⟨areaIndex (0,2,7),true,(173721/1000000)⟩, ⟨areaIndex (4,5,7),true,(91959/250000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 77,[482, 38, 481, 40, 28],⟨areaIndex (1,7,8),true,(145901/1000000)⟩⟩, .regular ⟨.polynomial 6,[23, 491, 13, 11, 476, 33, 49],⟨areaIndex (0,3,7),true,(50491/200000)⟩⟩,
   .regular ⟨.polynomial 63,[41, 11, 471, 18, 5, 484, 60],⟨areaIndex (2,5,7),true,(32421/200000)⟩⟩, .regular ⟨.polynomial 44,[15, 490, 16, 485, 478, 4, 421],⟨areaIndex (1,7,9),true,(59527/500000)⟩⟩,
   .regular ⟨.polynomial 64,[12, 1, 4, 49, 2, 25, 422],⟨areaIndex (0,4,7),true,(273149/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 8, 470, 50, 498, 27, 54],⟨areaIndex (0,3,8),true,(144251/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[18, 479, 19, 6, 481, 17, 424],⟨areaIndex (4,7,9),true,(19011/125000)⟩⟩, .regular ⟨.polynomial 47,[19, 21, 20, 472, 482, 466, 425],⟨areaIndex (4,8,9),true,(104953/500000)⟩⟩,
   .regular ⟨.polynomial 48,[25, 47, 489, 470, 490, 467, 36],⟨areaIndex (1,5,8),true,(236091/1000000)⟩⟩, .regular ⟨.polynomial 57,[482, 466, 478, 60, 23, 75, 57],⟨areaIndex (4,7,8),true,(166221/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[25, 500, 4, 52, 36, 41, 464],⟨areaIndex (7,8,9),true,(112851/1000000)⟩⟩, .regular ⟨.polynomial 78,[32, 501, 29, 53, 56, 4, 464],⟨areaIndex (5,7,9),true,(41067/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(41067/250000)⟩, ⟨areaIndex (7,8,9),true,(112851/1000000)⟩, ⟨areaIndex (4,7,8),true,(166221/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(236091/1000000)⟩, ⟨areaIndex (4,8,9),true,(104953/500000)⟩, ⟨areaIndex (4,7,9),true,(19011/125000)⟩,
   ⟨areaIndex (0,3,8),true,(144251/1000000)⟩, ⟨areaIndex (0,4,7),true,(273149/1000000)⟩, ⟨areaIndex (1,7,9),true,(59527/500000)⟩,
   ⟨areaIndex (2,5,7),true,(32421/200000)⟩, ⟨areaIndex (0,3,7),true,(50491/200000)⟩, ⟨areaIndex (1,7,8),true,(145901/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 14,[14, 10, 494],⟨areaIndex (0,1,3),true,(274329/500000)⟩⟩, .regular ⟨.polynomial 50,[15, 503, 9],⟨areaIndex (0,1,9),true,(415257/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[24, 9, 487],⟨areaIndex (0,2,4),true,(53987/100000)⟩⟩, .regular ⟨.polynomial 51,[25, 505, 57],⟨areaIndex (0,2,9),true,(393039/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 21, 478],⟨areaIndex (0,3,5),true,(168221/500000)⟩⟩, .regular ⟨.polynomial 79,[510, 22, 476],⟨areaIndex (0,4,5),true,(285191/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[500, 499, 18],⟨areaIndex (1,3,4),true,(335331/1000000)⟩⟩, .regular ⟨.polynomial 68,[501, 20, 60],⟨areaIndex (1,3,5),true,(819361/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[469, 11, 482],⟨areaIndex (1,3,8),false,(16527/25000)⟩⟩, .regular ⟨.polynomial 59,[503, 20, 61],⟨areaIndex (1,3,8),true,(218649/500000)⟩⟩,
   .regular ⟨.polynomial 60,[23, 18, 10],⟨areaIndex (1,5,9),true,(597987/1000000)⟩⟩, .regular ⟨.polynomial 52,[441, 26, 485],⟨areaIndex (2,3,8),false,(155247/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(155247/250000)⟩, ⟨areaIndex (1,5,9),true,(597987/1000000)⟩, ⟨areaIndex (1,3,8),true,(218649/500000)⟩,
   ⟨areaIndex (1,3,8),false,(16527/25000)⟩, ⟨areaIndex (1,3,5),true,(819361/1000000)⟩, ⟨areaIndex (1,3,4),true,(335331/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(285191/1000000)⟩, ⟨areaIndex (0,3,5),true,(168221/500000)⟩, ⟨areaIndex (0,2,9),true,(393039/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(53987/100000)⟩, ⟨areaIndex (0,1,9),true,(415257/1000000)⟩, ⟨areaIndex (0,1,3),true,(274329/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 53,[31, 493, 64],⟨areaIndex (2,3,8),true,(207109/500000)⟩⟩, .regular ⟨.polynomial 61,[498, 494, 15],⟨areaIndex (2,4,8),true,(352221/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 68, 14],⟨areaIndex (2,5,9),true,(452691/1000000)⟩⟩, .regular ⟨.polynomial 72,[496, 69, 16],⟨areaIndex (2,8,9),true,(332169/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[487, 18, 67],⟨areaIndex (4,5,7),true,(5797/15625)⟩⟩, .regular ⟨.polynomial 19,[488, 21, 486],⟨areaIndex (4,5,9),true,(197953/500000)⟩⟩,
   .regular ⟨.polynomial 20,[51],⟨areaIndex (2,4,9),false,(288363/1000000)⟩⟩, .regular ⟨.polynomial 20,[77],⟨areaIndex (2,4,5),false,(849449/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(302047/500000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (4,5,9),false,(547309/1000000)⟩⟩,
   .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [6, 59] ⟨areaIndex (2,4,9),true,(155397/1000000)⟩, .regular ⟨.polynomial 22,[17],⟨areaIndex (0,2,5),true,(285191/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(285191/1000000)⟩, ⟨areaIndex (2,4,9),true,(155397/1000000)⟩, ⟨areaIndex (4,5,9),false,(547309/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(302047/500000)⟩, ⟨areaIndex (2,4,5),false,(849449/1000000)⟩, ⟨areaIndex (2,4,9),false,(288363/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(197953/500000)⟩, ⟨areaIndex (4,5,7),true,(5797/15625)⟩, ⟨areaIndex (2,8,9),true,(332169/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(452691/1000000)⟩, ⟨areaIndex (2,4,8),true,(352221/1000000)⟩, ⟨areaIndex (2,3,8),true,(207109/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 23,[58],⟨areaIndex (3,4,5),false,(288363/1000000)⟩⟩, .regular ⟨.polynomial 24,[58],⟨areaIndex (2,3,4),false,(288363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[494, 520, 36, 40, 22, 523, 513],⟨areaIndex (2,7,9),true,(127223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[494, 35, 529, 41, 22, 19, 51],⟨areaIndex (3,5,7),true,(105229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[495, 36, 530, 42, 34, 18, 69],⟨areaIndex (3,7,8),true,(102481/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[496, 37, 531, 43, 46, 32, 498],⟨areaIndex (5,7,8),true,(113349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[496, 49, 40, 52, 535, 16, 507],⟨areaIndex (4,7,8),true,(4183/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[492, 3, 44, 525, 492],⟨areaIndex (1,5,7),false,(95251/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[493, 4, 45, 526, 53, 66],⟨areaIndex (2,3,7),true,(4963/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[494, 5, 46, 527, 26, 511],⟨areaIndex (3,4,7),true,(75641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[464, 508, 49, 21, 10, 29],⟨areaIndex (0,5,8),true,(50419/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[23, 6, 516, 2, 11, 30, 0],⟨areaIndex (0,5,7),true,(196969/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(196969/1000000)⟩, ⟨areaIndex (0,5,8),true,(50419/500000)⟩, ⟨areaIndex (3,4,7),true,(75641/500000)⟩,
   ⟨areaIndex (2,3,7),true,(4963/40000)⟩, ⟨areaIndex (1,5,7),false,(95251/200000)⟩, ⟨areaIndex (4,7,8),true,(4183/25000)⟩,
   ⟨areaIndex (5,7,8),true,(113349/1000000)⟩, ⟨areaIndex (3,7,8),true,(102481/500000)⟩, ⟨areaIndex (3,5,7),true,(105229/250000)⟩,
   ⟨areaIndex (2,7,9),true,(127223/1000000)⟩, ⟨areaIndex (2,3,4),false,(288363/1000000)⟩, ⟨areaIndex (3,4,5),false,(288363/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 19, 45, 521, 523, 512, 60],⟨areaIndex (3,7,9),true,(63433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[17, 508, 52, 23, 11, 12],⟨areaIndex (3,4,8),false,(111421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[18, 509, 53, 24, 525, 514, 62],⟨areaIndex (3,8,9),true,(13829/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[76, 8, 520, 524, 13, 1],⟨areaIndex (3,4,7),false,(227911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, false⟩,[75, 41, 13, 521, 78, 36],⟨areaIndex (0,2,7),true,(175453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[57, 510, 2, 515, 40, 557, 39],⟨areaIndex (0,1,8),true,(204009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[20, 511, 46, 513, 39, 18, 38],⟨areaIndex (0,2,8),true,(43349/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[21, 512, 47, 514, 23, 20],⟨areaIndex (2,4,8),false,(534363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[22, 513, 48, 515, 77, 29],⟨areaIndex (2,5,8),true,(39569/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[23, 514, 49, 516, 26, 24],⟨areaIndex (2,8,9),false,(111949/250000)⟩⟩,
   .regular ⟨.polynomial 26,[527, 16],⟨areaIndex (2,3,5),true,(713199/1000000)⟩⟩, .regular ⟨.polynomial 27,[528, 17],⟨areaIndex (2,4,5),true,(713199/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(713199/1000000)⟩, ⟨areaIndex (2,3,5),true,(713199/1000000)⟩, ⟨areaIndex (2,8,9),false,(111949/250000)⟩,
   ⟨areaIndex (2,5,8),true,(39569/200000)⟩, ⟨areaIndex (2,4,8),false,(534363/1000000)⟩, ⟨areaIndex (0,2,8),true,(43349/125000)⟩,
   ⟨areaIndex (0,1,8),true,(204009/1000000)⟩, ⟨areaIndex (0,2,7),true,(175453/1000000)⟩, ⟨areaIndex (3,4,7),false,(227911/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(13829/62500)⟩, ⟨areaIndex (3,4,8),false,(111421/500000)⟩, ⟨areaIndex (3,7,9),true,(63433/500000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 30,[7, 550, 21],⟨areaIndex (0,2,9),true,(98919/250000)⟩⟩, .regular ⟨.polynomial 73,[55, 14, 523],⟨areaIndex (0,3,5),true,(338089/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[555, 15, 521],⟨areaIndex (0,4,5),true,(143419/500000)⟩⟩, .regular ⟨.polynomial 31,[545, 544, 17],⟨areaIndex (1,3,4),true,(168641/500000)⟩⟩,
   .regular ⟨.polynomial 62,[546, 65, 24],⟨areaIndex (1,3,5),true,(828581/1000000)⟩⟩, .regular ⟨.polynomial 69,[20, 534, 24],⟨areaIndex (2,3,8),true,(422037/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[539, 535, 23],⟨areaIndex (2,4,8),true,(8833/25000)⟩⟩, .regular ⟨.polynomial 33,[64, 28, 55],⟨areaIndex (2,5,9),true,(113399/250000)⟩⟩,
   .regular ⟨.polynomial 35,[530, 17, 525],⟨areaIndex (3,5,9),true,(12727/31250)⟩⟩, .regular ⟨.polynomial 75,[528, 26, 27],⟨areaIndex (4,5,7),true,(373669/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 31, 9, 539, 12],⟨areaIndex (0,2,7),true,(90351/500000)⟩⟩, .regular ⟨.polynomial 39,[559, 546, 556, 77, 40],⟨areaIndex (1,2,3),true,(136417/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(136417/1000000)⟩, ⟨areaIndex (0,2,7),true,(90351/500000)⟩, ⟨areaIndex (4,5,7),true,(373669/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(12727/31250)⟩, ⟨areaIndex (2,5,9),true,(113399/250000)⟩, ⟨areaIndex (2,4,8),true,(8833/25000)⟩,
   ⟨areaIndex (2,3,8),true,(422037/1000000)⟩, ⟨areaIndex (1,3,5),true,(828581/1000000)⟩, ⟨areaIndex (1,3,4),true,(168641/500000)⟩,
   ⟨areaIndex (0,4,5),true,(143419/500000)⟩, ⟨areaIndex (0,3,5),true,(338089/1000000)⟩, ⟨areaIndex (0,2,9),true,(98919/250000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 40,[59, 538, 10, 8, 521],⟨areaIndex (0,3,4),true,(33339/200000)⟩⟩, .regular ⟨.polynomial 41,[1, 33, 555, 14, 522],⟨areaIndex (2,3,7),true,(7811/62500)⟩⟩,
   .regular ⟨.polynomial 83,[523, 22, 556, 540, 34],⟨areaIndex (1,3,4),false,(257797/500000)⟩⟩, .regular ⟨.polynomial 76,[39, 537, 13, 18, 493],⟨areaIndex (0,5,8),true,(10299/100000)⟩⟩,
   .regular ⟨.polynomial 84,[40, 7, 14, 8, 494],⟨areaIndex (0,5,9),true,(297137/1000000)⟩⟩, .regular ⟨.polynomial 85,[17, 539, 20, 543, 495],⟨areaIndex (4,5,8),true,(46707/500000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 535, 10, 0, 44],⟨areaIndex (2,5,8),true,(198607/1000000)⟩⟩, .regular ⟨.polynomial 81,[77, 560, 74, 561, 27],⟨areaIndex (0,1,7),true,(107237/500000)⟩⟩,
   .regular ⟨.polynomial 43,[562, 10, 561, 40, 28],⟨areaIndex (1,5,7),true,(324233/1000000)⟩⟩, .regular ⟨.polynomial 43,[563, 11, 562, 41, 37],⟨areaIndex (3,4,7),true,(155161/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[564, 39, 563, 41, 30],⟨areaIndex (1,7,8),true,(151911/1000000)⟩⟩, .regular ⟨.polynomial 86,[568, 14, 60, 558, 50],⟨areaIndex (1,3,9),true,(154757/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(154757/1000000)⟩, ⟨areaIndex (1,7,8),true,(151911/1000000)⟩, ⟨areaIndex (3,4,7),true,(155161/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(324233/1000000)⟩, ⟨areaIndex (0,1,7),true,(107237/500000)⟩, ⟨areaIndex (2,5,8),true,(198607/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(46707/500000)⟩, ⟨areaIndex (0,5,9),true,(297137/1000000)⟩, ⟨areaIndex (0,5,8),true,(10299/100000)⟩,
   ⟨areaIndex (1,3,4),false,(257797/500000)⟩, ⟨areaIndex (2,3,7),true,(7811/62500)⟩, ⟨areaIndex (0,3,4),true,(33339/200000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 6,[25, 574, 15, 13, 559, 36, 51],⟨areaIndex (0,3,7),true,(32743/125000)⟩⟩, .regular ⟨.polynomial 8,[21, 9, 551, 31, 20, 578, 533],⟨areaIndex (0,3,8),true,(148333/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[38, 2, 576, 21, 9, 568, 542],⟨areaIndex (5,7,9),true,(41447/250000)⟩⟩, .regular ⟨.polynomial 63,[45, 15, 556, 22, 8, 569, 66],⟨areaIndex (2,5,7),true,(167893/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 575, 20, 570, 563, 7, 506],⟨areaIndex (1,7,9),true,(60757/500000)⟩⟩, .regular ⟨.polynomial 64,[16, 1, 7, 53, 4, 29, 507],⟨areaIndex (0,4,7),true,(142809/500000)⟩⟩,
   .regular ⟨.polynomial 70,[21, 563, 22, 8, 565, 20, 508],⟨areaIndex (4,7,9),true,(15767/100000)⟩⟩, .regular ⟨.polynomial 47,[22, 24, 23, 556, 566, 13, 509],⟨areaIndex (4,8,9),true,(13421/62500)⟩⟩,
   .regular ⟨.polynomial 48,[28, 50, 573, 554, 574, 14, 40],⟨areaIndex (1,5,8),true,(24381/100000)⟩⟩, .regular ⟨.polynomial 57,[566, 550, 562, 63, 26, 6, 60],⟨areaIndex (4,7,8),true,(21529/125000)⟩⟩,
   .regular ⟨.polynomial 71,[28, 584, 8, 55, 39, 45, 548],⟨areaIndex (7,8,9),true,(115971/1000000)⟩⟩, .regular ⟨.polynomial 78,[35, 585, 32, 56, 59, 4, 548],⟨areaIndex (5,7,9),true,(83819/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(83819/500000)⟩, ⟨areaIndex (7,8,9),true,(115971/1000000)⟩, ⟨areaIndex (4,7,8),true,(21529/125000)⟩,
   ⟨areaIndex (1,5,8),true,(24381/100000)⟩, ⟨areaIndex (4,8,9),true,(13421/62500)⟩, ⟨areaIndex (4,7,9),true,(15767/100000)⟩,
   ⟨areaIndex (0,4,7),true,(142809/500000)⟩, ⟨areaIndex (1,7,9),true,(60757/500000)⟩, ⟨areaIndex (2,5,7),true,(167893/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(41447/250000)⟩, ⟨areaIndex (0,3,8),true,(148333/1000000)⟩, ⟨areaIndex (0,3,7),true,(32743/125000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 14,[16, 11, 578],⟨areaIndex (0,1,3),true,(284709/500000)⟩⟩, .regular ⟨.polynomial 66,[26, 7, 570],⟨areaIndex (0,2,4),true,(13983/25000)⟩⟩,
   .regular ⟨.polynomial 51,[27, 588, 59],⟨areaIndex (0,2,9),true,(16037/40000)⟩⟩, .regular ⟨.polynomial 15,[13, 23, 561],⟨areaIndex (0,3,5),true,(344323/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[593, 24, 22],⟨areaIndex (0,4,5),true,(72351/250000)⟩⟩, .regular ⟨.polynomial 67,[583, 582, 19],⟨areaIndex (1,3,4),true,(341161/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[584, 21, 62],⟨areaIndex (1,3,5),true,(838149/1000000)⟩⟩, .regular ⟨.polynomial 16,[552, 10, 565],⟨areaIndex (1,3,8),false,(653361/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[586, 21, 63],⟨areaIndex (1,3,8),true,(449873/1000000)⟩⟩, .regular ⟨.polynomial 60,[24, 16, 9],⟨areaIndex (1,5,9),true,(122677/200000)⟩⟩,
   .regular ⟨.polynomial 88,[32, 18, 66],⟨areaIndex (2,3,5),true,(142757/200000)⟩⟩, .regular ⟨.polynomial 52,[525, 28, 569],⟨areaIndex (2,3,8),false,(615393/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(615393/1000000)⟩, ⟨areaIndex (2,3,5),true,(142757/200000)⟩, ⟨areaIndex (1,5,9),true,(122677/200000)⟩,
   ⟨areaIndex (1,3,8),true,(449873/1000000)⟩, ⟨areaIndex (1,3,8),false,(653361/1000000)⟩, ⟨areaIndex (1,3,5),true,(838149/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(341161/1000000)⟩, ⟨areaIndex (0,4,5),true,(72351/250000)⟩, ⟨areaIndex (0,3,5),true,(344323/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(16037/40000)⟩, ⟨areaIndex (0,2,4),true,(13983/25000)⟩, ⟨areaIndex (0,1,3),true,(284709/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 53,[34, 577, 67],⟨areaIndex (2,3,8),true,(211469/500000)⟩⟩, .regular ⟨.polynomial 61,[582, 578, 15],⟨areaIndex (2,4,8),true,(44779/125000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 71, 14],⟨areaIndex (2,5,9),true,(231377/500000)⟩⟩, .regular ⟨.polynomial 72,[580, 72, 16],⟨areaIndex (2,8,9),true,(168097/500000)⟩⟩,
   .regular ⟨.polynomial 82,[34, 18, 70],⟨areaIndex (4,5,7),true,(75799/200000)⟩⟩, .regular ⟨.polynomial 19,[35, 79, 570],⟨areaIndex (4,8,9),false,(72179/200000)⟩⟩,
   .regular ⟨.polynomial 19,[36, 22, 571],⟨areaIndex (4,5,9),true,(8023/20000)⟩⟩, .regular ⟨.polynomial 20,[55],⟨areaIndex (2,4,9),false,(286801/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[81],⟨areaIndex (2,4,5),false,(844603/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(11977/20000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (4,5,9),false,(268623/500000)⟩⟩, .support 89 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [607, 44] ⟨areaIndex (1,2,3),true,(138383/1000000)⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(138383/1000000)⟩, ⟨areaIndex (4,5,9),false,(268623/500000)⟩, ⟨areaIndex (2,5,9),false,(11977/20000)⟩,
   ⟨areaIndex (2,4,5),false,(844603/1000000)⟩, ⟨areaIndex (2,4,9),false,(286801/1000000)⟩, ⟨areaIndex (4,5,9),true,(8023/20000)⟩,
   ⟨areaIndex (4,8,9),false,(72179/200000)⟩, ⟨areaIndex (4,5,7),true,(75799/200000)⟩, ⟨areaIndex (2,8,9),true,(168097/500000)⟩,
   ⟨areaIndex (2,5,9),true,(231377/500000)⟩, ⟨areaIndex (2,4,8),true,(44779/125000)⟩, ⟨areaIndex (2,3,8),true,(211469/500000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [8, 64] ⟨areaIndex (2,4,9),true,(160583/1000000)⟩, .regular ⟨.polynomial 22,[20],⟨areaIndex (0,2,5),true,(72351/250000)⟩⟩,
   .regular ⟨.polynomial 23,[15],⟨areaIndex (3,4,5),false,(57243/200000)⟩⟩, .regular ⟨.polynomial 24,[63],⟨areaIndex (2,3,4),false,(286801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[580, 606, 39, 44, 25, 609, 599],⟨areaIndex (2,7,9),true,(64061/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[580, 36, 615, 45, 25, 22, 56],⟨areaIndex (3,5,7),true,(17217/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[581, 37, 616, 46, 40, 21, 75],⟨areaIndex (3,7,8),true,(211629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[582, 38, 617, 47, 51, 34, 584],⟨areaIndex (5,7,8),true,(2877/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[577, 2, 47, 610, 577],⟨areaIndex (1,5,7),false,(233373/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[578, 3, 48, 611, 9, 22],⟨areaIndex (2,3,7),true,(25439/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[579, 4, 49, 612, 28, 596],⟨areaIndex (3,4,7),true,(39259/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[549, 593, 52, 22, 9, 31],⟨areaIndex (0,5,8),true,(105071/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(105071/1000000)⟩, ⟨areaIndex (3,4,7),true,(39259/250000)⟩, ⟨areaIndex (2,3,7),true,(25439/200000)⟩,
   ⟨areaIndex (1,5,7),false,(233373/500000)⟩, ⟨areaIndex (5,7,8),true,(2877/25000)⟩, ⟨areaIndex (3,7,8),true,(211629/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(17217/40000)⟩, ⟨areaIndex (2,7,9),true,(64061/500000)⟩, ⟨areaIndex (2,3,4),false,(286801/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(57243/200000)⟩, ⟨areaIndex (0,2,5),true,(72351/250000)⟩, ⟨areaIndex (2,4,9),true,(160583/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[550, 594, 53, 23, 72, 598],⟨areaIndex (4,5,8),true,(23373/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[25, 6, 602, 3, 11, 33, 1],⟨areaIndex (0,5,7),true,(102309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 21, 46, 607, 609, 598, 65],⟨areaIndex (3,7,9),true,(127603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[18, 2, 56, 25, 11, 12],⟨areaIndex (3,4,8),false,(27389/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[19, 3, 57, 26, 611, 600, 67],⟨areaIndex (3,8,9),true,(56573/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[81, 43, 606, 610, 13, 1],⟨areaIndex (3,4,7),false,(112553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, false⟩,[80, 43, 13, 607, 83, 39],⟨areaIndex (0,2,7),true,(22811/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[81, 44, 14, 608, 23, 25],⟨areaIndex (4,7,9),false,(133377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[21, 597, 48, 7, 42, 18, 41],⟨areaIndex (0,2,8),true,(177767/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[22, 598, 49, 8, 24, 20],⟨areaIndex (2,4,8),false,(20939/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[23, 599, 50, 9, 82, 31],⟨areaIndex (2,5,8),true,(203987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[24, 600, 51, 10, 27, 25],⟨areaIndex (2,8,9),false,(440621/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(440621/1000000)⟩, ⟨areaIndex (2,5,8),true,(203987/1000000)⟩, ⟨areaIndex (2,4,8),false,(20939/40000)⟩,
   ⟨areaIndex (0,2,8),true,(177767/500000)⟩, ⟨areaIndex (4,7,9),false,(133377/500000)⟩, ⟨areaIndex (0,2,7),true,(22811/125000)⟩,
   ⟨areaIndex (3,4,7),false,(112553/500000)⟩, ⟨areaIndex (3,8,9),true,(56573/250000)⟩, ⟨areaIndex (3,4,8),false,(27389/125000)⟩,
   ⟨areaIndex (3,7,9),true,(127603/1000000)⟩, ⟨areaIndex (0,5,7),true,(102309/500000)⟩, ⟨areaIndex (4,5,8),true,(23373/250000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 27,[613, 16],⟨areaIndex (2,4,5),true,(71493/100000)⟩⟩, .regular ⟨.polynomial 30,[6, 635, 20],⟨areaIndex (0,2,9),true,(40361/100000)⟩⟩,
   .regular ⟨.polynomial 73,[60, 14, 608],⟨areaIndex (0,3,5),true,(86601/250000)⟩⟩, .regular ⟨.polynomial 31,[629, 628, 16],⟨areaIndex (1,3,4),true,(85759/250000)⟩⟩,
   .regular ⟨.polynomial 62,[630, 67, 22],⟨areaIndex (1,3,5),true,(423829/500000)⟩⟩, .regular ⟨.polynomial 90,[19, 61, 23],⟨areaIndex (2,3,5),true,(725513/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[20, 619, 23],⟨areaIndex (2,3,8),true,(26989/62500)⟩⟩, .regular ⟨.polynomial 33,[63, 26, 55],⟨areaIndex (2,5,9),true,(463653/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[614, 15, 609],⟨areaIndex (3,5,9),true,(103073/250000)⟩⟩, .regular ⟨.polynomial 75,[20, 59, 25],⟨areaIndex (4,5,7),true,(95201/250000)⟩⟩,
   .regular ⟨.polynomial 91,[21, 62, 611],⟨areaIndex (4,5,9),true,(100307/250000)⟩⟩, .regular ⟨.polynomial 36,[660, 10, 33, 643, 608],⟨areaIndex (1,2,5),true,(16701/100000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(16701/100000)⟩, ⟨areaIndex (4,5,9),true,(100307/250000)⟩, ⟨areaIndex (4,5,7),true,(95201/250000)⟩,
   ⟨areaIndex (3,5,9),true,(103073/250000)⟩, ⟨areaIndex (2,5,9),true,(463653/1000000)⟩, ⟨areaIndex (2,3,8),true,(26989/62500)⟩,
   ⟨areaIndex (2,3,5),true,(725513/1000000)⟩, ⟨areaIndex (1,3,5),true,(423829/500000)⟩, ⟨areaIndex (1,3,4),true,(85759/250000)⟩,
   ⟨areaIndex (0,3,5),true,(86601/250000)⟩, ⟨areaIndex (0,2,9),true,(40361/100000)⟩, ⟨areaIndex (2,4,5),true,(71493/100000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 38,[15, 31, 10, 625, 12],⟨areaIndex (0,2,7),true,(23571/125000)⟩⟩, .regular ⟨.polynomial 55,[1, 632, 642, 7, 39],⟨areaIndex (1,2,3),true,(69303/500000)⟩⟩,
   .regular ⟨.polynomial 40,[61, 624, 11, 10, 607],⟨areaIndex (0,3,4),true,(17349/100000)⟩⟩, .regular ⟨.polynomial 41,[1, 33, 641, 9, 608],⟨areaIndex (2,3,7),true,(64197/500000)⟩⟩,
   .regular ⟨.polynomial 76,[38, 622, 13, 17, 578],⟨areaIndex (0,5,8),true,(107581/1000000)⟩⟩, .regular ⟨.polynomial 84,[39, 8, 14, 9, 579],⟨areaIndex (0,5,9),true,(308633/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[17, 624, 19, 628, 580],⟨areaIndex (4,5,8),true,(94221/1000000)⟩⟩, .regular ⟨.polynomial 42,[18, 620, 11, 0, 44],⟨areaIndex (2,5,8),true,(12817/62500)⟩⟩,
   .regular ⟨.polynomial 81,[79, 645, 74, 646, 26],⟨areaIndex (0,1,7),true,(226219/1000000)⟩⟩, .regular ⟨.polynomial 43,[647, 11, 646, 39, 27],⟨areaIndex (1,5,7),true,(6703/20000)⟩⟩,
   .regular ⟨.polynomial 43,[648, 12, 647, 40, 37],⟨areaIndex (3,4,7),true,(80819/500000)⟩⟩, .regular ⟨.polynomial 77,[649, 73, 648, 40, 29],⟨areaIndex (1,7,8),true,(158587/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(158587/1000000)⟩, ⟨areaIndex (3,4,7),true,(80819/500000)⟩, ⟨areaIndex (1,5,7),true,(6703/20000)⟩,
   ⟨areaIndex (0,1,7),true,(226219/1000000)⟩, ⟨areaIndex (2,5,8),true,(12817/62500)⟩, ⟨areaIndex (4,5,8),true,(94221/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(308633/1000000)⟩, ⟨areaIndex (0,5,8),true,(107581/1000000)⟩, ⟨areaIndex (2,3,7),true,(64197/500000)⟩,
   ⟨areaIndex (0,3,4),true,(17349/100000)⟩, ⟨areaIndex (1,2,3),true,(69303/500000)⟩, ⟨areaIndex (0,2,7),true,(23571/125000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 86,[653, 15, 62, 643, 50],⟨areaIndex (1,3,9),true,(31857/200000)⟩⟩, .regular ⟨.polynomial 6,[19, 659, 16, 12, 644, 35, 51],⟨areaIndex (0,3,7),true,(274271/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[36, 1, 660, 21, 8, 652, 626],⟨areaIndex (5,7,9),true,(171863/1000000)⟩⟩, .regular ⟨.polynomial 63,[43, 13, 640, 22, 7, 653, 67],⟨areaIndex (2,5,7),true,(174259/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 659, 20, 654, 647, 6, 590],⟨areaIndex (1,7,9),true,(6209/50000)⟩⟩, .regular ⟨.polynomial 64,[14, 1, 6, 51, 3, 28, 591],⟨areaIndex (0,4,7),true,(301097/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[649, 655, 5, 647, 659, 7, 34],⟨areaIndex (1,2,3),true,(36077/250000)⟩⟩, .regular ⟨.polynomial 47,[22, 65, 23, 640, 650, 12, 593],⟨areaIndex (4,8,9),true,(110021/500000)⟩⟩,
   .regular ⟨.polynomial 48,[28, 48, 657, 638, 658, 13, 38],⟨areaIndex (1,5,8),true,(252717/1000000)⟩⟩, .regular ⟨.polynomial 93,[18, 634, 642, 15, 670, 24, 58],⟨areaIndex (0,3,8),true,(154827/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[651, 635, 647, 23, 68, 7, 60],⟨areaIndex (4,7,8),true,(4489/25000)⟩⟩, .regular ⟨.polynomial 71,[28, 669, 1, 54, 38, 44, 633],⟨areaIndex (7,8,9),true,(59829/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(59829/500000)⟩, ⟨areaIndex (4,7,8),true,(4489/25000)⟩, ⟨areaIndex (0,3,8),true,(154827/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(252717/1000000)⟩, ⟨areaIndex (4,8,9),true,(110021/500000)⟩, ⟨areaIndex (1,2,3),true,(36077/250000)⟩,
   ⟨areaIndex (0,4,7),true,(301097/1000000)⟩, ⟨areaIndex (1,7,9),true,(6209/50000)⟩, ⟨areaIndex (2,5,7),true,(174259/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(171863/1000000)⟩, ⟨areaIndex (0,3,7),true,(274271/1000000)⟩, ⟨areaIndex (1,3,9),true,(31857/200000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 66,[23, 6, 653],⟨areaIndex (0,2,4),true,(116533/200000)⟩⟩, .regular ⟨.polynomial 51,[24, 671, 56],⟨areaIndex (0,2,9),true,(40969/100000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 21, 644],⟨areaIndex (0,3,5),true,(22213/62500)⟩⟩, .regular ⟨.polynomial 79,[676, 22, 20],⟨areaIndex (0,4,5),true,(147401/500000)⟩⟩,
   .regular ⟨.polynomial 67,[666, 665, 17],⟨areaIndex (1,3,4),true,(173819/500000)⟩⟩, .regular ⟨.polynomial 68,[667, 19, 59],⟨areaIndex (1,3,5),true,(34343/40000)⟩⟩,
   .regular ⟨.polynomial 16,[635, 9, 648],⟨areaIndex (1,3,8),false,(322227/500000)⟩⟩, .regular ⟨.polynomial 59,[669, 19, 60],⟨areaIndex (1,3,8),true,(28951/62500)⟩⟩,
   .regular ⟨.polynomial 60,[22, 15, 17],⟨areaIndex (1,5,9),true,(631193/1000000)⟩⟩, .regular ⟨.polynomial 88,[29, 17, 63],⟨areaIndex (2,3,5),true,(366539/500000)⟩⟩,
   .regular ⟨.polynomial 52,[608, 26, 652],⟨areaIndex (2,3,8),false,(19029/31250)⟩⟩, .regular ⟨.polynomial 53,[31, 660, 64],⟨areaIndex (2,3,8),true,(433023/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(433023/1000000)⟩, ⟨areaIndex (2,3,8),false,(19029/31250)⟩, ⟨areaIndex (2,3,5),true,(366539/500000)⟩,
   ⟨areaIndex (1,5,9),true,(631193/1000000)⟩, ⟨areaIndex (1,3,8),true,(28951/62500)⟩, ⟨areaIndex (1,3,8),false,(322227/500000)⟩,
   ⟨areaIndex (1,3,5),true,(34343/40000)⟩, ⟨areaIndex (1,3,4),true,(173819/500000)⟩, ⟨areaIndex (0,4,5),true,(147401/500000)⟩,
   ⟨areaIndex (0,3,5),true,(22213/62500)⟩, ⟨areaIndex (0,2,9),true,(40969/100000)⟩, ⟨areaIndex (0,2,4),true,(116533/200000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 61,[665, 661, 13],⟨areaIndex (2,4,8),true,(9139/25000)⟩⟩, .regular ⟨.polynomial 17,[21, 68, 22],⟨areaIndex (2,5,9),true,(118561/250000)⟩⟩,
   .regular ⟨.polynomial 72,[663, 69, 14],⟨areaIndex (2,8,9),true,(17039/50000)⟩⟩, .regular ⟨.polynomial 82,[32, 16, 67],⟨areaIndex (4,5,7),true,(388861/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[33, 77, 653],⟨areaIndex (4,8,9),false,(14001/40000)⟩⟩, .regular ⟨.polynomial 19,[34, 21, 654],⟨areaIndex (4,5,9),true,(407263/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[53],⟨areaIndex (2,4,9),false,(28507/100000)⟩⟩, .regular ⟨.polynomial 20,[78],⟨areaIndex (2,4,5),false,(839417/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(592737/1000000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (4,5,9),false,(131439/250000)⟩⟩,
   .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [7, 60] ⟨areaIndex (2,4,9),true,(104/625)⟩, .regular ⟨.polynomial 22,[19],⟨areaIndex (0,2,5),true,(147401/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(147401/500000)⟩, ⟨areaIndex (2,4,9),true,(104/625)⟩, ⟨areaIndex (4,5,9),false,(131439/250000)⟩,
   ⟨areaIndex (2,5,9),false,(592737/1000000)⟩, ⟨areaIndex (2,4,5),false,(839417/1000000)⟩, ⟨areaIndex (2,4,9),false,(28507/100000)⟩,
   ⟨areaIndex (4,5,9),true,(407263/1000000)⟩, ⟨areaIndex (4,8,9),false,(14001/40000)⟩, ⟨areaIndex (4,5,7),true,(388861/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(17039/50000)⟩, ⟨areaIndex (2,5,9),true,(118561/250000)⟩, ⟨areaIndex (2,4,8),true,(9139/25000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 23,[14],⟨areaIndex (3,4,5),false,(133461/500000)⟩⟩, .regular ⟨.polynomial 24,[60],⟨areaIndex (2,3,4),false,(28507/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[662, 688, 36, 41, 24, 691, 681],⟨areaIndex (2,7,9),true,(64561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[662, 34, 697, 42, 24, 21, 54],⟨areaIndex (3,5,7),true,(88371/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[663, 35, 698, 43, 30, 20, 71],⟨areaIndex (3,7,8),true,(109903/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[664, 36, 699, 44, 48, 32, 666],⟨areaIndex (5,7,8),true,(23429/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[659, 2, 44, 692, 659],⟨areaIndex (1,5,7),false,(113829/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[660, 3, 45, 693, 36, 21],⟨areaIndex (2,3,7),true,(133249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[661, 4, 46, 694, 27, 678],⟨areaIndex (3,4,7),true,(32773/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[631, 675, 49, 21, 9, 30],⟨areaIndex (0,5,8),true,(22117/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[632, 676, 50, 22, 69, 680],⟨areaIndex (4,5,8),true,(94333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[24, 6, 684, 3, 11, 32, 1],⟨areaIndex (0,5,7),true,(214473/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(214473/1000000)⟩, ⟨areaIndex (4,5,8),true,(94333/1000000)⟩, ⟨areaIndex (0,5,8),true,(22117/200000)⟩,
   ⟨areaIndex (3,4,7),true,(32773/200000)⟩, ⟨areaIndex (2,3,7),true,(133249/1000000)⟩, ⟨areaIndex (1,5,7),false,(113829/250000)⟩,
   ⟨areaIndex (5,7,8),true,(23429/200000)⟩, ⟨areaIndex (3,7,8),true,(109903/500000)⟩, ⟨areaIndex (3,5,7),true,(88371/200000)⟩,
   ⟨areaIndex (2,7,9),true,(64561/500000)⟩, ⟨areaIndex (2,3,4),false,(28507/100000)⟩, ⟨areaIndex (3,4,5),false,(133461/500000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 20, 44, 689, 691, 680, 63],⟨areaIndex (3,7,9),true,(64187/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[17, 2, 53, 24, 11, 12],⟨areaIndex (3,4,8),false,(51881/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[18, 3, 54, 25, 693, 682, 65],⟨areaIndex (3,8,9),true,(232049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[77, 40, 688, 692, 13, 1],⟨areaIndex (3,4,7),false,(220649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, false⟩,[76, 40, 13, 689, 79, 38],⟨areaIndex (0,2,7),true,(190659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[77, 41, 14, 690, 22, 24],⟨areaIndex (4,7,9),false,(64627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[20, 679, 46, 7, 41, 18, 40],⟨areaIndex (0,2,8),true,(73267/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[21, 680, 47, 8, 78, 29],⟨areaIndex (2,5,8),true,(211553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[22, 681, 48, 9, 25, 23],⟨areaIndex (2,8,9),false,(107991/250000)⟩⟩, .regular ⟨.polynomial 27,[694, 15],⟨areaIndex (2,4,5),true,(143399/200000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 716, 19],⟨areaIndex (0,2,9),true,(412781/1000000)⟩⟩, .regular ⟨.polynomial 73,[49, 13, 689],⟨areaIndex (0,3,5),true,(89603/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(89603/250000)⟩, ⟨areaIndex (0,2,9),true,(412781/1000000)⟩, ⟨areaIndex (2,4,5),true,(143399/200000)⟩,
   ⟨areaIndex (2,8,9),false,(107991/250000)⟩, ⟨areaIndex (2,5,8),true,(211553/1000000)⟩, ⟨areaIndex (0,2,8),true,(73267/200000)⟩,
   ⟨areaIndex (4,7,9),false,(64627/250000)⟩, ⟨areaIndex (0,2,7),true,(190659/1000000)⟩, ⟨areaIndex (3,4,7),false,(220649/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(232049/1000000)⟩, ⟨areaIndex (3,4,8),false,(51881/250000)⟩, ⟨areaIndex (3,7,9),true,(64187/500000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 74,[721, 14, 13],⟨areaIndex (0,4,5),true,(148959/500000)⟩⟩, .regular ⟨.polynomial 31,[711, 710, 16],⟨areaIndex (1,3,4),true,(69973/200000)⟩⟩,
   .regular ⟨.polynomial 62,[712, 64, 22],⟨areaIndex (1,3,5),true,(174001/200000)⟩⟩, .regular ⟨.polynomial 90,[19, 59, 23],⟨areaIndex (2,3,5),true,(749363/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[20, 701, 23],⟨areaIndex (2,3,8),true,(89211/200000)⟩⟩, .regular ⟨.polynomial 33,[61, 26, 62],⟨areaIndex (2,5,9),true,(118811/250000)⟩⟩,
   .regular ⟨.polynomial 35,[696, 15, 691],⟨areaIndex (3,5,9),true,(418049/1000000)⟩⟩, .regular ⟨.polynomial 75,[20, 56, 25],⟨areaIndex (4,5,7),true,(195519/500000)⟩⟩,
   .regular ⟨.polynomial 91,[21, 60, 693],⟨areaIndex (4,5,9),true,(3259/8000)⟩⟩, .regular ⟨.polynomial 38,[14, 30, 10, 706, 12],⟨areaIndex (0,2,7),true,(99187/500000)⟩⟩,
   .regular ⟨.polynomial 41,[63, 30, 720, 6, 687],⟨areaIndex (2,3,7),true,(67389/500000)⟩⟩, .regular ⟨.polynomial 83,[688, 19, 721, 705, 31],⟨areaIndex (1,3,4),false,(474887/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(474887/1000000)⟩, ⟨areaIndex (2,3,7),true,(67389/500000)⟩, ⟨areaIndex (0,2,7),true,(99187/500000)⟩,
   ⟨areaIndex (4,5,9),true,(3259/8000)⟩, ⟨areaIndex (4,5,7),true,(195519/500000)⟩, ⟨areaIndex (3,5,9),true,(418049/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(118811/250000)⟩, ⟨areaIndex (2,3,8),true,(89211/200000)⟩, ⟨areaIndex (2,3,5),true,(749363/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(174001/200000)⟩, ⟨areaIndex (1,3,4),true,(69973/200000)⟩, ⟨areaIndex (0,4,5),true,(148959/500000)⟩] ++ state55

theorem steps56_checked : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 76,[36, 702, 12, 16, 658],⟨areaIndex (0,5,8),true,(4553/40000)⟩⟩, .regular ⟨.polynomial 84,[37, 6, 13, 7, 659],⟨areaIndex (0,5,9),true,(80919/250000)⟩⟩,
   .regular ⟨.polynomial 85,[16, 704, 18, 708, 660],⟨areaIndex (4,5,8),true,(95209/1000000)⟩⟩, .regular ⟨.polynomial 42,[17, 700, 9, 0, 41],⟨areaIndex (2,5,8),true,(212889/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[74, 725, 70, 726, 24],⟨areaIndex (0,1,7),true,(60627/250000)⟩⟩, .regular ⟨.polynomial 94,[727, 718, 726, 6, 25],⟨areaIndex (1,2,7),true,(24001/250000)⟩⟩,
   .regular ⟨.polynomial 43,[728, 10, 727, 38, 26],⟨areaIndex (1,5,7),true,(7021/20000)⟩⟩, .regular ⟨.polynomial 43,[729, 11, 728, 39, 36],⟨areaIndex (3,4,7),true,(170121/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[37, 28, 730, 12, 40],⟨areaIndex (1,4,7),false,(145067/1000000)⟩⟩, .regular ⟨.polynomial 77,[731, 70, 730, 40, 29],⟨areaIndex (1,7,8),true,(84163/500000)⟩⟩,
   .regular ⟨.polynomial 95,[23, 15, 8, 725, 49],⟨areaIndex (0,3,9),true,(341913/1000000)⟩⟩, .regular ⟨.polynomial 86,[736, 16, 62, 726, 50],⟨areaIndex (1,3,9),true,(1317/8000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(1317/8000)⟩, ⟨areaIndex (0,3,9),true,(341913/1000000)⟩, ⟨areaIndex (1,7,8),true,(84163/500000)⟩,
   ⟨areaIndex (1,4,7),false,(145067/1000000)⟩, ⟨areaIndex (3,4,7),true,(170121/1000000)⟩, ⟨areaIndex (1,5,7),true,(7021/20000)⟩,
   ⟨areaIndex (1,2,7),true,(24001/250000)⟩, ⟨areaIndex (0,1,7),true,(60627/250000)⟩, ⟨areaIndex (2,5,8),true,(212889/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(95209/1000000)⟩, ⟨areaIndex (0,5,9),true,(80919/250000)⟩, ⟨areaIndex (0,5,8),true,(4553/40000)⟩] ++ state56

theorem steps57_checked : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 6,[20, 742, 17, 14, 727, 36, 51],⟨areaIndex (0,3,7),true,(58227/200000)⟩⟩, .regular ⟨.polynomial 87,[37, 1, 743, 22, 11, 735, 709],⟨areaIndex (5,7,9),true,(89729/500000)⟩⟩,
   .regular ⟨.polynomial 63,[44, 79, 723, 23, 10, 736, 67],⟨areaIndex (2,5,7),true,(182501/1000000)⟩⟩, .regular ⟨.polynomial 96,[721, 10, 26, 737, 27, 736, 44],⟨areaIndex (0,3,4),true,(183591/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 10, 22, 738, 731, 9, 674],⟨areaIndex (1,7,9),true,(64487/500000)⟩⟩, .regular ⟨.polynomial 92,[732, 738, 5, 730, 742, 9, 35],⟨areaIndex (1,2,3),true,(38471/250000)⟩⟩,
   .regular ⟨.polynomial 70,[23, 731, 24, 10, 733, 22, 676],⟨areaIndex (4,7,9),true,(172099/1000000)⟩⟩, .regular ⟨.polynomial 47,[24, 66, 25, 724, 734, 16, 677],⟨areaIndex (4,8,9),true,(226983/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[30, 50, 741, 722, 742, 17, 40],⟨areaIndex (1,5,8),true,(132537/500000)⟩⟩, .regular ⟨.polynomial 93,[5, 718, 726, 19, 754, 26, 59],⟨areaIndex (0,3,8),true,(163677/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[23, 719, 731, 27, 29, 8, 61],⟨areaIndex (3,7,8),true,(110893/500000)⟩⟩, .regular ⟨.polynomial 57,[736, 720, 732, 26, 70, 9, 62],⟨areaIndex (4,7,8),true,(37837/200000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(37837/200000)⟩, ⟨areaIndex (3,7,8),true,(110893/500000)⟩, ⟨areaIndex (0,3,8),true,(163677/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(132537/500000)⟩, ⟨areaIndex (4,8,9),true,(226983/1000000)⟩, ⟨areaIndex (4,7,9),true,(172099/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(38471/250000)⟩, ⟨areaIndex (1,7,9),true,(64487/500000)⟩, ⟨areaIndex (0,3,4),true,(183591/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(182501/1000000)⟩, ⟨areaIndex (5,7,9),true,(89729/500000)⟩, ⟨areaIndex (0,3,7),true,(58227/200000)⟩] ++ state57

theorem steps58_checked : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 71,[31, 754, 2, 57, 41, 47, 718],⟨areaIndex (7,8,9),true,(124521/1000000)⟩⟩, .regular ⟨.polynomial 14,[20, 12, 747],⟨areaIndex (0,1,3),true,(626643/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 756, 9],⟨areaIndex (0,1,9),true,(232241/500000)⟩⟩, .regular ⟨.polynomial 98,[29, 14, 28],⟨areaIndex (0,2,3),true,(624287/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[30, 758, 61],⟨areaIndex (0,2,9),true,(26281/62500)⟩⟩, .regular ⟨.polynomial 15,[7, 28, 731],⟨areaIndex (0,3,5),true,(185251/500000)⟩⟩,
   .regular ⟨.polynomial 79,[763, 29, 27],⟨areaIndex (0,4,5),true,(151017/500000)⟩⟩, .regular ⟨.polynomial 67,[753, 752, 23],⟨areaIndex (1,3,4),true,(356121/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[754, 25, 64],⟨areaIndex (1,3,5),true,(177181/200000)⟩⟩, .regular ⟨.polynomial 68,[722, 755, 26],⟨areaIndex (3,5,7),false,(546121/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[756, 24, 11],⟨areaIndex (1,3,8),true,(60389/125000)⟩⟩, .regular ⟨.polynomial 99,[26, 28, 39],⟨areaIndex (1,4,5),true,(597021/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(597021/1000000)⟩, ⟨areaIndex (1,3,8),true,(60389/125000)⟩, ⟨areaIndex (3,5,7),false,(546121/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(177181/200000)⟩, ⟨areaIndex (1,3,4),true,(356121/1000000)⟩, ⟨areaIndex (0,4,5),true,(151017/500000)⟩,
   ⟨areaIndex (0,3,5),true,(185251/500000)⟩, ⟨areaIndex (0,2,9),true,(26281/62500)⟩, ⟨areaIndex (0,2,3),true,(624287/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(232241/500000)⟩, ⟨areaIndex (0,1,3),true,(626643/1000000)⟩, ⟨areaIndex (7,8,9),true,(124521/1000000)⟩] ++ state58

theorem steps59_checked : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 100,[757, 19, 17],⟨areaIndex (1,4,9),true,(394073/1000000)⟩⟩, .regular ⟨.polynomial 60,[30, 20, 23],⟨areaIndex (1,5,9),true,(329741/500000)⟩⟩,
   .regular ⟨.polynomial 88,[39, 23, 70],⟨areaIndex (2,3,5),true,(379567/500000)⟩⟩, .regular ⟨.polynomial 52,[697, 35, 741],⟨areaIndex (2,3,8),false,(601111/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[41, 749, 17],⟨areaIndex (2,3,8),true,(112391/250000)⟩⟩, .regular ⟨.polynomial 61,[754, 750, 17],⟨areaIndex (2,4,8),true,(75037/200000)⟩⟩,
   .regular ⟨.polynomial 17,[27, 75, 28],⟨areaIndex (2,5,9),true,(491081/1000000)⟩⟩, .regular ⟨.polynomial 72,[752, 76, 18],⟨areaIndex (2,8,9),true,(346643/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[41, 20, 74],⟨areaIndex (4,5,7),true,(401539/1000000)⟩⟩, .regular ⟨.polynomial 19,[42, 25, 742],⟨areaIndex (4,5,9),true,(51899/125000)⟩⟩,
   .regular ⟨.polynomial 101,[20],⟨areaIndex (0,3,4),false,(373357/1000000)⟩⟩, .regular ⟨.polynomial 20,[84],⟨areaIndex (2,4,5),false,(521/625)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(521/625)⟩, ⟨areaIndex (0,3,4),false,(373357/1000000)⟩, ⟨areaIndex (4,5,9),true,(51899/125000)⟩,
   ⟨areaIndex (4,5,7),true,(401539/1000000)⟩, ⟨areaIndex (2,8,9),true,(346643/1000000)⟩, ⟨areaIndex (2,5,9),true,(491081/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(75037/200000)⟩, ⟨areaIndex (2,3,8),true,(112391/250000)⟩, ⟨areaIndex (2,3,8),false,(601111/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(379567/500000)⟩, ⟨areaIndex (1,5,9),true,(329741/500000)⟩, ⟨areaIndex (1,4,9),true,(394073/1000000)⟩] ++ state59

theorem steps60_checked : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(73101/125000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (4,5,9),false,(508919/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[19],⟨areaIndex (0,2,5),true,(151017/500000)⟩⟩, .regular ⟨.polynomial 23,[12],⟨areaIndex (3,4,5),false,(120433/500000)⟩⟩,
   .regular ⟨.polynomial 24,[66],⟨areaIndex (2,3,4),false,(56601/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[748, 36, 783, 48, 23, 20, 58],⟨areaIndex (3,5,7),true,(456659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[749, 37, 784, 49, 32, 19, 75],⟨areaIndex (3,7,8),true,(46149/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[750, 38, 785, 50, 54, 34, 752],⟨areaIndex (5,7,8),true,(60039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[745, 2, 49, 778, 38, 17],⟨areaIndex (2,3,7),true,(14227/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[746, 3, 50, 779, 782, 772, 14],⟨areaIndex (2,7,9),true,(130389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[716, 760, 54, 17, 7, 28],⟨areaIndex (0,5,8),true,(29483/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[717, 761, 55, 18, 73, 765],⟨areaIndex (4,5,8),true,(47673/500000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(47673/500000)⟩, ⟨areaIndex (0,5,8),true,(29483/250000)⟩, ⟨areaIndex (2,7,9),true,(130389/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(14227/100000)⟩, ⟨areaIndex (5,7,8),true,(60039/500000)⟩, ⟨areaIndex (3,7,8),true,(46149/200000)⟩,
   ⟨areaIndex (3,5,7),true,(456659/1000000)⟩, ⟨areaIndex (2,3,4),false,(56601/200000)⟩, ⟨areaIndex (3,4,5),false,(120433/500000)⟩,
   ⟨areaIndex (0,2,5),true,(151017/500000)⟩, ⟨areaIndex (4,5,9),false,(508919/1000000)⟩, ⟨areaIndex (2,5,9),false,(73101/125000)⟩] ++ state60

theorem steps61_checked : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[20, 5, 769, 3, 9, 30, 1],⟨areaIndex (0,5,7),true,(113839/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[12, 47, 3, 46, 13, 11],⟨areaIndex (4,5,7),false,(273209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,8,9, true⟩,[13, 48, 4, 47, 18, 759],⟨areaIndex (7,8,9),true,(31777/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, false⟩,[78, 0, 5, 772, 80, 34],⟨areaIndex (0,2,7),true,(201109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[30, 8, 9, 766, 34, 3],⟨areaIndex (0,5,8),true,(24047/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[15, 762, 45, 5, 79, 22],⟨areaIndex (2,5,8),true,(223027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,5, true⟩,[16, 763, 46, 6, 16],⟨areaIndex (4,5,8),false,(23617/125000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(23617/125000)⟩, ⟨areaIndex (2,5,8),true,(223027/1000000)⟩, ⟨areaIndex (0,5,8),true,(24047/200000)⟩,
   ⟨areaIndex (0,2,7),true,(201109/1000000)⟩, ⟨areaIndex (7,8,9),true,(31777/250000)⟩, ⟨areaIndex (4,5,7),false,(273209/500000)⟩,
   ⟨areaIndex (0,5,7),true,(113839/500000)⟩] ++ state61

theorem steps62_checked : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(626643/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(60627/250000)⟩,
   ⟨areaIndex (0,1,9),true,(232241/500000)⟩, ⟨areaIndex (0,2,3),true,(624287/1000000)⟩, ⟨areaIndex (0,2,5),true,(151017/500000)⟩,
   ⟨areaIndex (0,2,7),true,(201109/1000000)⟩, ⟨areaIndex (0,2,9),true,(26281/62500)⟩, ⟨areaIndex (0,3,4),false,(373357/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(185251/500000)⟩, ⟨areaIndex (0,3,8),true,(163677/1000000)⟩, ⟨areaIndex (0,3,9),true,(341913/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(113839/500000)⟩, ⟨areaIndex (0,5,8),true,(24047/200000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(24001/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(356121/1000000)⟩, ⟨areaIndex (1,3,4),false,(474887/1000000)⟩, ⟨areaIndex (1,3,5),true,(177181/200000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(597021/1000000)⟩, ⟨areaIndex (1,4,9),true,(394073/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(7021/20000)⟩, ⟨areaIndex (1,5,8),true,(132537/500000)⟩, ⟨areaIndex (1,5,9),true,(329741/500000)⟩,
   ⟨areaIndex (1,7,9),true,(64487/500000)⟩, ⟨areaIndex (2,3,4),false,(56601/200000)⟩, ⟨areaIndex (2,3,8),true,(112391/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(143399/200000)⟩, ⟨areaIndex (2,4,5),false,(521/625)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(75037/200000)⟩, ⟨areaIndex (2,5,7),true,(182501/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(223027/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(130389/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(120433/500000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(546121/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(418049/1000000)⟩, ⟨areaIndex (4,5,7),true,(401539/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(273209/500000)⟩, ⟨areaIndex (4,5,8),true,(47673/500000)⟩, ⟨areaIndex (4,5,8),false,(23617/125000)⟩,
   ⟨areaIndex (4,5,9),false,(508919/1000000)⟩]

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
  have hb57 := replayFast_sound hs hx hr hb56 steps56_checked
  have hb58 := replayFast_sound hs hx hr hb57 steps57_checked
  have hb59 := replayFast_sound hs hx hr hb58 steps58_checked
  have hb60 := replayFast_sound hs hx hr hb59 steps59_checked
  have hb61 := replayFast_sound hs hx hr hb60 steps60_checked
  have hb62 := replayFast_sound hs hx hr hb61 steps61_checked
  have hb63 := replayFast_sound hs hx hr hb62 steps62_checked
  have hsub : exported.all (state62.contains) = true := by decide +kernel
  intro e he
  exact hb63 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppppmmStage0
