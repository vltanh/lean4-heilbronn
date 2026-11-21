module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((45169/100000),(881577/1000000)), ((83193/200000),(907/1000)), ((45169/100000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((2876/15625),(788577/1000000)), ((119863/1000000),(313713/500000)), ((21133/200000),(282321/500000)), ((10339/31250),(448587/500000)), ((71/100),(1)), ((119863/1000000),(10856/15625))]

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
   Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(1347089039/1562500000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(95799283/100000000)⟩,
   ⟨areaIndex (2,3,4),false,(54831/100000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(30015327593/40000000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(346725160087/500000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩,
   ⟨areaIndex (0,1,9),false,(345082484767/500000000000)⟩, ⟨areaIndex (0,1,3),false,(407671031323/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(45169/100000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (1347089039/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (95799283/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (54831/100000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (30015327593/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (45169/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 7 2 3 5 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 8 1 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 8 1 3 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 9 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,1,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,3,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,1,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,1,9) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,2,9) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,3,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,4,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,5,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,8,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (3,5,7) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (4,5,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 0 4 2 3 5 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 1 3 2 5 7 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 5 0 3 7 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 5 8 1 3 4 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 7 9 0 2 3 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 7 9 2 3 4 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,3,5,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,3,5,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,3,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (2,5,7,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def terms51 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (1,3,5) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 7 2 3 4 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨2,0,5,7,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,2,7,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 2 5 0 3 4 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57]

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
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   clause51_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 33, 27],⟨areaIndex (3,5,7),false,(771993/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 27, 20],⟨areaIndex (2,3,8),false,(771993/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 31, 29],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 29, 19],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 41, 43, 42, 10],⟨areaIndex (1,5,7),true,(12059/100000)⟩⟩, .regular ⟨.polynomial 5,[35, 30, 34, 31, 1],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 27, 37, 29, 9],⟨areaIndex (3,5,9),true,(33371/250000)⟩⟩, .regular ⟨.polynomial 7,[47, 21, 2, 26, 6],⟨areaIndex (1,5,8),true,(98131/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 22, 2, 24, 5],⟨areaIndex (2,5,8),true,(106857/1000000)⟩⟩, .regular ⟨.polynomial 9,[43, 56, 2, 64, 40, 58, 9],⟨areaIndex (0,3,7),true,(99293/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 58, 33, 68, 50, 60, 14],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 11,[51, 36, 31, 54, 50, 2, 9],⟨areaIndex (1,5,7),true,(130087/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(130087/1000000)⟩, ⟨areaIndex (0,3,8),true,(22491/200000)⟩, ⟨areaIndex (0,3,7),true,(99293/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(106857/1000000)⟩, ⟨areaIndex (1,5,8),true,(98131/1000000)⟩, ⟨areaIndex (3,5,9),true,(33371/250000)⟩,
   ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (1,5,7),true,(12059/100000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (2,3,8),false,(771993/1000000)⟩, ⟨areaIndex (3,5,7),false,(771993/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[52, 59, 64, 48, 72, 30, 25],⟨areaIndex (5,7,9),true,(12159/100000)⟩⟩, .regular ⟨.polynomial 13,[72, 3, 52],⟨areaIndex (0,1,3),true,(285293/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 62, 33],⟨areaIndex (0,3,5),true,(59691/200000)⟩⟩, .regular ⟨.polynomial 15,[20, 7, 34],⟨areaIndex (1,3,8),false,(2497/3125)⟩⟩,
   .regular ⟨.polynomial 16,[46],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 17,[68],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 18,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 18,[53],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 19,[50],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[34, 60, 11, 80, 75, 63, 52],⟨areaIndex (2,7,9),true,(22843/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[34, 58, 69, 81, 75, 63, 43],⟨areaIndex (3,4,7),true,(121629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[32, 1, 70, 78, 73, 51, 38],⟨areaIndex (4,7,8),true,(14743/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(14743/125000)⟩, ⟨areaIndex (3,4,7),true,(121629/1000000)⟩, ⟨areaIndex (2,7,9),true,(22843/200000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (1,3,8),false,(2497/3125)⟩,
   ⟨areaIndex (0,3,5),true,(59691/200000)⟩, ⟨areaIndex (0,1,3),true,(285293/1000000)⟩, ⟨areaIndex (5,7,9),true,(12159/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[32, 43, 72, 13, 71, 42, 11],⟨areaIndex (7,8,9),true,(24163/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[32, 41, 73, 75, 11, 66, 65],⟨areaIndex (1,3,8),true,(65899/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[33, 42, 74, 76, 85, 63, 14],⟨areaIndex (1,7,8),true,(19489/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[34, 43, 75, 77, 17, 4, 47],⟨areaIndex (3,7,8),true,(123509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[12, 0, 1, 67, 70, 59, 52],⟨areaIndex (2,7,9),true,(14331/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 48, 20, 61, 90, 15, 89],⟨areaIndex (0,1,8),true,(57827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[11, 49, 21, 62, 76, 35],⟨areaIndex (1,3,8),false,(762451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[12, 50, 22, 63, 12],⟨areaIndex (2,3,8),false,(707143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 51, 23, 64, 67, 33],⟨areaIndex (2,4,8),false,(673371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[1, 5, 58, 66, 67, 24],⟨areaIndex (2,5,7),true,(26331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[35, 51, 0, 63, 15, 57],⟨areaIndex (3,5,7),false,(345923/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[36, 52, 1, 64, 66, 56, 28],⟨areaIndex (3,7,9),true,(9727/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(9727/100000)⟩, ⟨areaIndex (3,5,7),false,(345923/500000)⟩, ⟨areaIndex (2,5,7),true,(26331/250000)⟩,
   ⟨areaIndex (2,4,8),false,(673371/1000000)⟩, ⟨areaIndex (2,3,8),false,(707143/1000000)⟩, ⟨areaIndex (1,3,8),false,(762451/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(57827/500000)⟩, ⟨areaIndex (2,7,9),true,(14331/125000)⟩, ⟨areaIndex (3,7,8),true,(123509/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(19489/200000)⟩, ⟨areaIndex (1,3,8),true,(65899/200000)⟩, ⟨areaIndex (7,8,9),true,(24163/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[37, 53, 2, 65, 37],⟨areaIndex (4,5,7),false,(683253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[38, 53, 28, 65, 20, 37],⟨areaIndex (2,8,9),false,(351889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[39, 54, 29, 66, 17, 18],⟨areaIndex (3,4,8),false,(26891/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[6, 15, 64, 68, 69, 30],⟨areaIndex (2,5,7),true,(110607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[7, 16, 65, 69, 19, 1],⟨areaIndex (3,4,7),false,(32327/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[3, 16, 12, 66, 102, 11, 98],⟨areaIndex (0,1,7),true,(121269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[7, 56, 14, 61, 28, 102, 0],⟨areaIndex (0,1,8),true,(15331/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[6, 57, 19, 59, 73, 3],⟨areaIndex (2,5,8),true,(109517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[7, 58, 20, 60, 24, 3],⟨areaIndex (3,4,8),false,(2579/10000)⟩⟩, .regular ⟨.polynomial 20,[18, 59],⟨areaIndex (1,3,5),true,(139459/200000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 36, 85],⟨areaIndex (0,1,3),true,(156781/500000)⟩⟩, .regular ⟨.polynomial 22,[5, 94, 83],⟨areaIndex (0,1,9),true,(307269/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(307269/1000000)⟩, ⟨areaIndex (0,1,3),true,(156781/500000)⟩, ⟨areaIndex (1,3,5),true,(139459/200000)⟩,
   ⟨areaIndex (3,4,8),false,(2579/10000)⟩, ⟨areaIndex (2,5,8),true,(109517/1000000)⟩, ⟨areaIndex (0,1,8),true,(15331/125000)⟩,
   ⟨areaIndex (0,1,7),true,(121269/1000000)⟩, ⟨areaIndex (3,4,7),false,(32327/125000)⟩, ⟨areaIndex (2,5,7),true,(110607/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(26891/100000)⟩, ⟨areaIndex (2,8,9),false,(351889/500000)⟩, ⟨areaIndex (4,5,7),false,(683253/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 23,[103, 95, 19],⟨areaIndex (0,2,9),true,(37581/125000)⟩⟩, .regular ⟨.polynomial 24,[88, 86, 26],⟨areaIndex (1,3,4),true,(307629/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[51, 79, 10],⟨areaIndex (4,5,7),false,(67797/100000)⟩⟩, .regular ⟨.polynomial 25,[80, 76, 27],⟨areaIndex (2,4,8),true,(37993/125000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 23, 39],⟨areaIndex (2,5,9),true,(69369/200000)⟩⟩, .regular ⟨.polynomial 27,[78, 24, 28],⟨areaIndex (2,8,9),true,(3043/10000)⟩⟩,
   .regular ⟨.polynomial 28,[73, 26, 68],⟨areaIndex (3,5,7),true,(309509/1000000)⟩⟩, .regular ⟨.polynomial 29,[71, 31, 69],⟨areaIndex (4,5,7),true,(37993/125000)⟩⟩,
   .regular ⟨.polynomial 30,[117, 86, 38, 101, 66],⟨areaIndex (1,2,5),true,(161509/1000000)⟩⟩, .regular ⟨.polynomial 31,[102, 88, 99, 92, 40],⟨areaIndex (1,2,3),true,(24157/200000)⟩⟩,
   .regular ⟨.polynomial 32,[93, 5, 89, 88, 39],⟨areaIndex (2,4,9),true,(23289/200000)⟩⟩, .regular ⟨.polynomial 5,[89, 84, 88, 15, 26],⟨areaIndex (2,5,7),true,(55487/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(55487/500000)⟩, ⟨areaIndex (2,4,9),true,(23289/200000)⟩, ⟨areaIndex (1,2,3),true,(24157/200000)⟩,
   ⟨areaIndex (1,2,5),true,(161509/1000000)⟩, ⟨areaIndex (4,5,7),true,(37993/125000)⟩, ⟨areaIndex (3,5,7),true,(309509/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(3043/10000)⟩, ⟨areaIndex (2,5,9),true,(69369/200000)⟩, ⟨areaIndex (2,4,8),true,(37993/125000)⟩,
   ⟨areaIndex (4,5,7),false,(67797/100000)⟩, ⟨areaIndex (1,3,4),true,(307629/1000000)⟩, ⟨areaIndex (0,2,9),true,(37581/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[13, 83, 45, 10, 65],⟨areaIndex (0,3,4),true,(4887/40000)⟩⟩, .regular ⟨.polynomial 34,[3, 6, 100, 95, 66],⟨areaIndex (2,3,7),true,(102937/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[96, 83, 93, 85, 41],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩, .regular ⟨.polynomial 35,[119, 84, 2, 4, 42],⟨areaIndex (0,4,9),true,(18377/100000)⟩⟩,
   .regular ⟨.polynomial 36,[94, 85, 5, 87, 43],⟨areaIndex (4,5,9),true,(246311/1000000)⟩⟩, .regular ⟨.polynomial 37,[13, 86, 6, 87, 44],⟨areaIndex (4,8,9),true,(25553/200000)⟩⟩,
   .regular ⟨.polynomial 8,[96, 80, 6, 82, 15],⟨areaIndex (2,5,8),true,(110421/1000000)⟩⟩, .regular ⟨.polynomial 38,[106, 11, 104, 12, 26],⟨areaIndex (1,5,7),true,(220601/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 89, 4, 99, 51],⟨areaIndex (0,3,9),true,(5889/40000)⟩⟩, .regular ⟨.polynomial 40,[100, 3, 15, 90, 52],⟨areaIndex (3,8,9),true,(131313/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 126, 17, 9, 101, 121, 51],⟨areaIndex (0,4,9),true,(48611/250000)⟩⟩, .regular ⟨.polynomial 10,[21, 119, 94, 28, 25, 121, 75],⟨areaIndex (0,3,8),true,(2379/20000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(2379/20000)⟩, ⟨areaIndex (0,4,9),true,(48611/250000)⟩, ⟨areaIndex (3,8,9),true,(131313/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(5889/40000)⟩, ⟨areaIndex (1,5,7),true,(220601/1000000)⟩, ⟨areaIndex (2,5,8),true,(110421/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(25553/200000)⟩, ⟨areaIndex (4,5,9),true,(246311/1000000)⟩, ⟨areaIndex (0,4,9),true,(18377/100000)⟩,
   ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (2,3,7),true,(102937/1000000)⟩, ⟨areaIndex (0,3,4),true,(4887/40000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[86, 14, 97, 26, 5, 111, 41],⟨areaIndex (2,5,7),true,(113253/1000000)⟩⟩, .regular ⟨.polynomial 43,[37, 55, 120, 107, 4, 0, 73],⟨areaIndex (0,3,7),true,(1571/12500)⟩⟩,
   .regular ⟨.polynomial 44,[24, 88, 111, 93, 113, 90, 33],⟨areaIndex (1,5,8),true,(22189/125000)⟩⟩, .regular ⟨.polynomial 45,[109, 122, 60, 46, 57, 39, 86],⟨areaIndex (5,7,9),true,(71489/500000)⟩⟩,
   .regular ⟨.polynomial 46,[111, 0, 99, 47, 106, 40, 57],⟨areaIndex (4,7,9),true,(2097/20000)⟩⟩, .regular ⟨.polynomial 13,[35, 3, 116],⟨areaIndex (0,1,3),true,(339949/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 126, 97],⟨areaIndex (0,3,5),true,(6099/20000)⟩⟩, .regular ⟨.polynomial 47,[84, 118, 11],⟨areaIndex (3,5,7),false,(67657/100000)⟩⟩,
   .regular ⟨.polynomial 15,[85, 5, 99],⟨areaIndex (1,3,8),false,(719659/1000000)⟩⟩, .regular ⟨.polynomial 48,[62, 14, 100],⟨areaIndex (2,3,8),false,(703579/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 107, 54],⟨areaIndex (2,3,8),true,(159723/500000)⟩⟩, .regular ⟨.polynomial 50,[10, 54, 7],⟨areaIndex (2,5,9),true,(370879/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(370879/1000000)⟩, ⟨areaIndex (2,3,8),true,(159723/500000)⟩, ⟨areaIndex (2,3,8),false,(703579/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(719659/1000000)⟩, ⟨areaIndex (3,5,7),false,(67657/100000)⟩, ⟨areaIndex (0,3,5),true,(6099/20000)⟩,
   ⟨areaIndex (0,1,3),true,(339949/1000000)⟩, ⟨areaIndex (4,7,9),true,(2097/20000)⟩, ⟨areaIndex (5,7,9),true,(71489/500000)⟩,
   ⟨areaIndex (1,5,8),true,(22189/125000)⟩, ⟨areaIndex (0,3,7),true,(1571/12500)⟩, ⟨areaIndex (2,5,7),true,(113253/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 51,[19],⟨areaIndex (2,5,9),false,(753689/1000000)⟩⟩, .regular ⟨.polynomial 51,[1],⟨areaIndex (4,5,9),false,(629121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[99, 125, 12, 44, 37, 128, 117],⟨areaIndex (2,7,9),true,(29171/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[99, 123, 134, 45, 26, 37, 108],⟨areaIndex (3,4,7),true,(31463/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[100, 124, 135, 46, 16, 62, 18],⟨areaIndex (3,7,8),true,(149493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[98, 2, 136, 144, 10, 123, 26],⟨areaIndex (3,5,7),true,(311247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[99, 3, 137, 145, 141, 120, 25],⟨areaIndex (4,5,7),true,(311851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[100, 4, 138, 146, 141, 39, 25],⟨areaIndex (4,7,8),true,(1968/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[99, 108, 140, 142, 14, 42, 46],⟨areaIndex (1,3,8),true,(5597/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[100, 109, 141, 143, 51, 130, 25],⟨areaIndex (1,7,8),true,(55841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[101, 110, 142, 144, 141, 17, 18],⟨areaIndex (7,8,9),true,(10041/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[100, 5, 27, 134, 37, 129],⟨areaIndex (2,3,7),true,(103149/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(103149/1000000)⟩, ⟨areaIndex (7,8,9),true,(10041/100000)⟩, ⟨areaIndex (1,7,8),true,(55841/500000)⟩,
   ⟨areaIndex (1,3,8),true,(5597/15625)⟩, ⟨areaIndex (4,7,8),true,(1968/15625)⟩, ⟨areaIndex (4,5,7),true,(311851/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(311247/1000000)⟩, ⟨areaIndex (3,7,8),true,(149493/1000000)⟩, ⟨areaIndex (3,4,7),true,(31463/250000)⟩,
   ⟨areaIndex (2,7,9),true,(29171/250000)⟩, ⟨areaIndex (4,5,9),false,(629121/1000000)⟩, ⟨areaIndex (2,5,9),false,(753689/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,4,5, true⟩,[101, 6, 28, 135, 100, 76],⟨areaIndex (4,5,7),false,(41909/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[16, 8, 3, 136, 139, 128, 43],⟨areaIndex (2,7,9),true,(24061/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[79, 117, 31, 15, 159, 20, 158],⟨areaIndex (0,1,8),true,(15383/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[80, 118, 32, 16, 134, 100],⟨areaIndex (2,4,8),false,(669441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[18, 11, 125, 4, 43, 54, 25],⟨areaIndex (1,5,7),true,(58669/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[102, 10, 28, 130, 132, 122, 38],⟨areaIndex (3,7,9),true,(108421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[103, 118, 35, 50, 85, 17],⟨areaIndex (2,8,9),false,(309053/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[104, 119, 36, 51, 134, 124, 40],⟨areaIndex (3,8,9),true,(717/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[4, 12, 129, 133, 83, 59],⟨areaIndex (3,4,7),false,(32101/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[2, 10, 7, 130, 166, 6, 57],⟨areaIndex (0,1,7),true,(13109/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[26, 120, 17, 125, 28, 166, 0],⟨areaIndex (0,1,8),true,(6609/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[10, 121, 15, 123, 87, 2],⟨areaIndex (3,4,8),false,(128369/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(128369/500000)⟩, ⟨areaIndex (0,1,8),true,(6609/50000)⟩, ⟨areaIndex (0,1,7),true,(13109/100000)⟩,
   ⟨areaIndex (3,4,7),false,(32101/125000)⟩, ⟨areaIndex (3,8,9),true,(717/5000)⟩, ⟨areaIndex (2,8,9),false,(309053/500000)⟩,
   ⟨areaIndex (3,7,9),true,(108421/1000000)⟩, ⟨areaIndex (1,5,7),true,(58669/250000)⟩, ⟨areaIndex (2,4,8),false,(669441/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(15383/125000)⟩, ⟨areaIndex (2,7,9),true,(24061/200000)⟩, ⟨areaIndex (4,5,7),false,(41909/62500)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[14, 122],⟨areaIndex (1,3,5),true,(177883/250000)⟩⟩, .regular ⟨.polynomial 21,[3, 35, 148],⟨areaIndex (0,1,3),true,(34977/100000)⟩⟩,
   .regular ⟨.polynomial 23,[165, 157, 12],⟨areaIndex (0,2,9),true,(61261/200000)⟩⟩, .regular ⟨.polynomial 24,[150, 148, 23],⟨areaIndex (1,3,4),true,(77963/250000)⟩⟩,
   .regular ⟨.polynomial 52,[117, 151, 11],⟨areaIndex (3,5,7),false,(132499/200000)⟩⟩, .regular ⟨.polynomial 25,[142, 138, 21],⟨areaIndex (2,4,8),true,(19497/62500)⟩⟩,
   .regular ⟨.polynomial 26,[41, 16, 38],⟨areaIndex (2,5,9),true,(47067/125000)⟩⟩, .regular ⟨.polynomial 27,[140, 17, 20],⟨areaIndex (2,8,9),true,(62743/200000)⟩⟩,
   .regular ⟨.polynomial 28,[135, 27, 130],⟨areaIndex (3,5,7),true,(335493/1000000)⟩⟩, .regular ⟨.polynomial 32,[152, 2, 148, 147, 98],⟨areaIndex (2,4,9),true,(60161/500000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 141, 39, 6, 123],⟨areaIndex (0,3,4),true,(64447/500000)⟩⟩, .regular ⟨.polynomial 34,[61, 2, 158, 153, 124],⟨areaIndex (2,3,7),true,(106107/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(106107/1000000)⟩, ⟨areaIndex (0,3,4),true,(64447/500000)⟩, ⟨areaIndex (2,4,9),true,(60161/500000)⟩,
   ⟨areaIndex (3,5,7),true,(335493/1000000)⟩, ⟨areaIndex (2,8,9),true,(62743/200000)⟩, ⟨areaIndex (2,5,9),true,(47067/125000)⟩,
   ⟨areaIndex (2,4,8),true,(19497/62500)⟩, ⟨areaIndex (3,5,7),false,(132499/200000)⟩, ⟨areaIndex (1,3,4),true,(77963/250000)⟩,
   ⟨areaIndex (0,2,9),true,(61261/200000)⟩, ⟨areaIndex (0,1,3),true,(34977/100000)⟩, ⟨areaIndex (1,3,5),true,(177883/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[150, 141, 2, 143, 34],⟨areaIndex (2,3,4),true,(120377/1000000)⟩⟩, .regular ⟨.polynomial 36,[151, 142, 3, 144, 100],⟨areaIndex (4,5,9),true,(24749/100000)⟩⟩,
   .regular ⟨.polynomial 53,[156, 136, 49, 141, 9],⟨areaIndex (2,5,8),true,(2833/25000)⟩⟩, .regular ⟨.polynomial 39,[12, 144, 52, 154, 106],⟨areaIndex (0,3,9),true,(38047/250000)⟩⟩,
   .regular ⟨.polynomial 41,[61, 180, 9, 5, 155, 175, 105],⟨areaIndex (0,4,9),true,(12577/62500)⟩⟩, .regular ⟨.polynomial 10,[13, 173, 148, 18, 16, 175, 129],⟨areaIndex (0,3,8),true,(121903/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[140, 68, 151, 17, 3, 165, 45],⟨areaIndex (2,5,7),true,(61101/500000)⟩⟩, .regular ⟨.polynomial 54,[148, 171, 9, 166, 158, 164, 106],⟨areaIndex (1,7,9),true,(93097/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[26, 110, 175, 162, 4, 1, 43],⟨areaIndex (0,3,7),true,(30089/200000)⟩⟩, .regular ⟨.polynomial 44,[17, 143, 166, 148, 168, 145, 24],⟨areaIndex (1,5,8),true,(180291/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[164, 177, 51, 32, 112, 28, 141],⟨areaIndex (5,7,9),true,(37329/250000)⟩⟩, .regular ⟨.polynomial 13,[25, 2, 170],⟨areaIndex (0,1,3),true,(74907/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(74907/200000)⟩, ⟨areaIndex (5,7,9),true,(37329/250000)⟩, ⟨areaIndex (1,5,8),true,(180291/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(30089/200000)⟩, ⟨areaIndex (1,7,9),true,(93097/1000000)⟩, ⟨areaIndex (2,5,7),true,(61101/500000)⟩,
   ⟨areaIndex (0,3,8),true,(121903/1000000)⟩, ⟨areaIndex (0,4,9),true,(12577/62500)⟩, ⟨areaIndex (0,3,9),true,(38047/250000)⟩,
   ⟨areaIndex (2,5,8),true,(2833/25000)⟩, ⟨areaIndex (4,5,9),true,(24749/100000)⟩, ⟨areaIndex (2,3,4),true,(120377/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 14,[6, 180, 151],⟨areaIndex (0,3,5),true,(307903/1000000)⟩⟩, .regular ⟨.polynomial 15,[138, 3, 152],⟨areaIndex (1,3,8),false,(8961/12500)⟩⟩,
   .regular ⟨.polynomial 48,[115, 11, 153],⟨areaIndex (2,3,8),false,(17517/25000)⟩⟩, .regular ⟨.polynomial 49,[15, 160, 46],⟨areaIndex (2,3,8),true,(1743/5000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 38, 5],⟨areaIndex (2,5,9),true,(391823/1000000)⟩⟩, .regular ⟨.polynomial 51,[15],⟨areaIndex (2,5,9),false,(75251/100000)⟩⟩,
   .regular ⟨.polynomial 51,[1],⟨areaIndex (4,5,9),false,(608177/1000000)⟩⟩, .regular ⟨.polynomial 19,[18],⟨areaIndex (2,4,5),false,(879623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[152, 12, 187, 34, 21, 28, 161],⟨areaIndex (3,4,7),true,(31833/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[153, 13, 188, 35, 15, 48, 37],⟨areaIndex (3,7,8),true,(39457/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[153, 22, 13, 197, 192, 28, 164],⟨areaIndex (4,7,8),true,(130409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[152, 45, 190, 198, 194, 173, 21],⟨areaIndex (4,5,7),true,(156419/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(156419/500000)⟩, ⟨areaIndex (4,7,8),true,(130409/1000000)⟩, ⟨areaIndex (3,7,8),true,(39457/250000)⟩,
   ⟨areaIndex (3,4,7),true,(31833/250000)⟩, ⟨areaIndex (2,4,5),false,(879623/1000000)⟩, ⟨areaIndex (4,5,9),false,(608177/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(75251/100000)⟩, ⟨areaIndex (2,5,9),true,(391823/1000000)⟩, ⟨areaIndex (2,3,8),true,(1743/5000)⟩,
   ⟨areaIndex (2,3,8),false,(17517/25000)⟩, ⟨areaIndex (1,3,8),false,(8961/12500)⟩, ⟨areaIndex (0,3,5),true,(307903/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[152, 163, 192, 18, 191, 42, 13],⟨areaIndex (7,8,9),true,(102429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[152, 161, 193, 195, 13, 33, 36],⟨areaIndex (1,3,8),true,(36727/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[153, 162, 194, 196, 40, 183, 45],⟨areaIndex (1,7,8),true,(57273/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,4,5, true⟩,[152, 30, 46, 186, 151, 127],⟨areaIndex (4,5,7),false,(331181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[14, 6, 1, 187, 190, 179, 32],⟨areaIndex (2,7,9),true,(121633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[130, 168, 26, 13, 28, 9],⟨areaIndex (2,4,8),false,(664491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[15, 8, 175, 30, 211, 18, 43],⟨areaIndex (0,1,7),true,(1363/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[16, 9, 176, 31, 94, 42, 21],⟨areaIndex (1,5,7),true,(59339/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 8, 25, 181, 183, 173, 89],⟨areaIndex (3,7,9),true,(21691/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[13, 169, 30, 39, 184, 174, 90],⟨areaIndex (3,8,9),true,(144843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[4, 11, 179, 183, 133, 46],⟨areaIndex (3,4,7),false,(256279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[17, 24, 6, 28, 137, 44],⟨areaIndex (0,2,7),true,(47419/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(47419/500000)⟩, ⟨areaIndex (3,4,7),false,(256279/1000000)⟩, ⟨areaIndex (3,8,9),true,(144843/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(21691/200000)⟩, ⟨areaIndex (1,5,7),true,(59339/250000)⟩, ⟨areaIndex (0,1,7),true,(1363/10000)⟩,
   ⟨areaIndex (2,4,8),false,(664491/1000000)⟩, ⟨areaIndex (2,7,9),true,(121633/1000000)⟩, ⟨areaIndex (4,5,7),false,(331181/500000)⟩,
   ⟨areaIndex (1,7,8),true,(57273/500000)⟩, ⟨areaIndex (1,3,8),true,(36727/100000)⟩, ⟨areaIndex (7,8,9),true,(102429/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[43, 170, 14, 175, 24, 216, 5],⟨areaIndex (0,1,8),true,(138599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[9, 171, 14, 173, 137, 2],⟨areaIndex (3,4,8),false,(51211/200000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 172],⟨areaIndex (1,3,5),true,(178599/250000)⟩⟩, .regular ⟨.polynomial 21,[8, 30, 198],⟨areaIndex (0,1,3),true,(75949/200000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 207, 11],⟨areaIndex (0,2,9),true,(309471/1000000)⟩⟩, .regular ⟨.polynomial 24,[200, 198, 20],⟨areaIndex (1,3,4),true,(78333/250000)⟩⟩,
   .regular ⟨.polynomial 52,[167, 201, 10],⟨areaIndex (3,5,7),false,(131963/200000)⟩⟩, .regular ⟨.polynomial 25,[192, 188, 20],⟨areaIndex (2,4,8),true,(316409/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[37, 15, 33],⟨areaIndex (2,5,9),true,(393151/1000000)⟩⟩, .regular ⟨.polynomial 27,[190, 16, 20],⟨areaIndex (2,8,9),true,(158531/500000)⟩⟩,
   .regular ⟨.polynomial 28,[185, 24, 180],⟨areaIndex (3,5,7),true,(85957/250000)⟩⟩, .regular ⟨.polynomial 29,[183, 24, 181],⟨areaIndex (4,5,7),true,(316409/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(316409/1000000)⟩, ⟨areaIndex (3,5,7),true,(85957/250000)⟩, ⟨areaIndex (2,8,9),true,(158531/500000)⟩,
   ⟨areaIndex (2,5,9),true,(393151/1000000)⟩, ⟨areaIndex (2,4,8),true,(316409/1000000)⟩, ⟨areaIndex (3,5,7),false,(131963/200000)⟩,
   ⟨areaIndex (1,3,4),true,(78333/250000)⟩, ⟨areaIndex (0,2,9),true,(309471/1000000)⟩, ⟨areaIndex (0,1,3),true,(75949/200000)⟩,
   ⟨areaIndex (1,3,5),true,(178599/250000)⟩, ⟨areaIndex (3,4,8),false,(51211/200000)⟩, ⟨areaIndex (0,1,8),true,(138599/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 55,[150, 19, 7, 41, 30],⟨areaIndex (0,2,7),true,(11919/125000)⟩⟩, .regular ⟨.polynomial 31,[214, 200, 211, 48, 152],⟨areaIndex (1,2,3),true,(121379/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[49, 5, 201, 200, 151],⟨areaIndex (2,4,9),true,(61669/500000)⟩⟩, .regular ⟨.polynomial 33,[11, 194, 38, 9, 176],⟨areaIndex (0,3,4),true,(1331/10000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 5, 211, 206, 177],⟨areaIndex (2,3,7),true,(10733/100000)⟩⟩, .regular ⟨.polynomial 36,[203, 194, 2, 196, 34],⟨areaIndex (2,3,4),true,(15623/125000)⟩⟩,
   .regular ⟨.polynomial 36,[204, 195, 3, 197, 153],⟨areaIndex (4,5,9),true,(124203/500000)⟩⟩, .regular ⟨.polynomial 53,[209, 189, 48, 194, 12],⟨areaIndex (2,5,8),true,(57521/500000)⟩⟩,
   .regular ⟨.polynomial 38,[215, 8, 213, 9, 21],⟨areaIndex (1,5,7),true,(23959/100000)⟩⟩, .regular ⟨.polynomial 39,[16, 198, 52, 208, 160],⟨areaIndex (0,3,9),true,(155213/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[115, 234, 13, 6, 209, 229, 159],⟨areaIndex (0,4,9),true,(205417/1000000)⟩⟩, .regular ⟨.polynomial 10,[17, 227, 202, 22, 20, 229, 183],⟨areaIndex (0,3,8),true,(123039/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(123039/1000000)⟩, ⟨areaIndex (0,4,9),true,(205417/1000000)⟩, ⟨areaIndex (0,3,9),true,(155213/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(23959/100000)⟩, ⟨areaIndex (2,5,8),true,(57521/500000)⟩, ⟨areaIndex (4,5,9),true,(124203/500000)⟩,
   ⟨areaIndex (2,3,4),true,(15623/125000)⟩, ⟨areaIndex (2,3,7),true,(10733/100000)⟩, ⟨areaIndex (0,3,4),true,(1331/10000)⟩,
   ⟨areaIndex (2,4,9),true,(61669/500000)⟩, ⟨areaIndex (1,2,3),true,(121379/1000000)⟩, ⟨areaIndex (0,2,7),true,(11919/125000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 42,[194, 10, 205, 21, 4, 219, 46],⟨areaIndex (2,5,7),true,(30837/250000)⟩⟩, .regular ⟨.polynomial 54,[202, 225, 10, 220, 212, 218, 160],⟨areaIndex (1,7,9),true,(47007/500000)⟩⟩,
   .regular ⟨.polynomial 43,[29, 164, 229, 216, 4, 1, 44],⟨areaIndex (0,3,7),true,(151421/1000000)⟩⟩, .regular ⟨.polynomial 44,[21, 197, 220, 202, 222, 199, 28],⟨areaIndex (1,5,8),true,(453/2500)⟩⟩,
   .regular ⟨.polynomial 45,[218, 231, 51, 35, 166, 31, 195],⟨areaIndex (5,7,9),true,(30039/200000)⟩⟩, .regular ⟨.polynomial 46,[11, 0, 208, 36, 215, 32, 166],⟨areaIndex (4,7,9),true,(116153/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[35, 3, 225],⟨areaIndex (0,1,3),true,(380721/1000000)⟩⟩, .regular ⟨.polynomial 56,[18, 234, 38],⟨areaIndex (0,2,9),true,(61997/200000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 236, 207],⟨areaIndex (0,3,5),true,(309039/1000000)⟩⟩, .regular ⟨.polynomial 47,[194, 228, 12],⟨areaIndex (3,5,7),false,(657581/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[195, 6, 209],⟨areaIndex (1,3,8),false,(715971/1000000)⟩⟩, .regular ⟨.polynomial 48,[172, 15, 210],⟨areaIndex (2,3,8),false,(349479/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(349479/500000)⟩, ⟨areaIndex (1,3,8),false,(715971/1000000)⟩, ⟨areaIndex (3,5,7),false,(657581/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(309039/1000000)⟩, ⟨areaIndex (0,2,9),true,(61997/200000)⟩, ⟨areaIndex (0,1,3),true,(380721/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(116153/1000000)⟩, ⟨areaIndex (5,7,9),true,(30039/200000)⟩, ⟨areaIndex (1,5,8),true,(453/2500)⟩,
   ⟨areaIndex (0,3,7),true,(151421/1000000)⟩, ⟨areaIndex (1,7,9),true,(47007/500000)⟩, ⟨areaIndex (2,5,7),true,(30837/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 49,[19, 217, 50],⟨areaIndex (2,3,8),true,(179079/500000)⟩⟩, .regular ⟨.polynomial 50,[12, 44, 8],⟨areaIndex (2,5,9),true,(49397/125000)⟩⟩,
   .regular ⟨.polynomial 51,[19],⟨areaIndex (2,5,9),false,(375797/500000)⟩⟩, .regular ⟨.polynomial 51,[1],⟨areaIndex (4,5,9),false,(75603/125000)⟩⟩,
   .regular ⟨.polynomial 19,[22],⟨areaIndex (2,4,5),false,(109377/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[209, 15, 244, 46, 25, 35, 218],⟨areaIndex (3,4,7),true,(16019/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[210, 16, 245, 47, 18, 52, 44],⟨areaIndex (3,7,8),true,(32051/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[210, 26, 16, 30, 249, 35, 221],⟨areaIndex (4,7,8),true,(65709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[207, 216, 248, 250, 13, 38, 41],⟨areaIndex (1,3,8),true,(9237/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[208, 217, 249, 251, 50, 238, 24],⟨areaIndex (1,7,8),true,(1447/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[209, 218, 250, 252, 249, 16, 17],⟨areaIndex (7,8,9),true,(10263/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[12, 4, 1, 242, 245, 234, 37],⟨areaIndex (2,7,9),true,(15263/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(15263/125000)⟩, ⟨areaIndex (7,8,9),true,(10263/100000)⟩, ⟨areaIndex (1,7,8),true,(1447/12500)⟩,
   ⟨areaIndex (1,3,8),true,(9237/25000)⟩, ⟨areaIndex (4,7,8),true,(65709/500000)⟩, ⟨areaIndex (3,7,8),true,(32051/200000)⟩,
   ⟨areaIndex (3,4,7),true,(16019/125000)⟩, ⟨areaIndex (2,4,5),false,(109377/125000)⟩, ⟨areaIndex (4,5,9),false,(75603/125000)⟩,
   ⟨areaIndex (2,5,9),false,(375797/500000)⟩, ⟨areaIndex (2,5,9),true,(49397/125000)⟩, ⟨areaIndex (2,3,8),true,(179079/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[185, 223, 28, 11, 30, 7],⟨areaIndex (2,4,8),false,(329229/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 6, 230, 32, 266, 18, 48],⟨areaIndex (0,1,7),true,(34571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 38, 25, 235, 237, 227, 143],⟨areaIndex (3,7,9),true,(108537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 223, 31, 43, 238, 228, 144],⟨areaIndex (3,8,9),true,(145861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 8, 233, 237, 187, 50],⟨areaIndex (3,4,7),false,(255727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[14, 24, 5, 28, 191, 21],⟨areaIndex (0,2,7),true,(96199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[20, 224, 11, 229, 23, 270, 4],⟨areaIndex (0,1,8),true,(2189/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[21, 225, 12, 230, 245, 30],⟨areaIndex (2,5,8),true,(23119/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[22, 226, 13, 231, 192, 3],⟨areaIndex (3,4,8),false,(127807/500000)⟩⟩, .regular ⟨.polynomial 20,[11, 227],⟨areaIndex (1,3,5),true,(71561/100000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 31, 253],⟨areaIndex (0,1,3),true,(76541/200000)⟩⟩, .regular ⟨.polynomial 23,[5, 262, 11],⟨areaIndex (0,2,9),true,(311303/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(311303/1000000)⟩, ⟨areaIndex (0,1,3),true,(76541/200000)⟩, ⟨areaIndex (1,3,5),true,(71561/100000)⟩,
   ⟨areaIndex (3,4,8),false,(127807/500000)⟩, ⟨areaIndex (2,5,8),true,(23119/200000)⟩, ⟨areaIndex (0,1,8),true,(2189/15625)⟩,
   ⟨areaIndex (0,2,7),true,(96199/1000000)⟩, ⟨areaIndex (3,4,7),false,(255727/1000000)⟩, ⟨areaIndex (3,8,9),true,(145861/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(108537/1000000)⟩, ⟨areaIndex (0,1,7),true,(34571/250000)⟩, ⟨areaIndex (2,4,8),false,(329229/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 24,[255, 253, 18],⟨areaIndex (1,3,4),true,(39269/125000)⟩⟩, .regular ⟨.polynomial 1,[198, 5, 236],⟨areaIndex (2,3,8),false,(139681/200000)⟩⟩,
   .regular ⟨.polynomial 25,[247, 243, 18],⟨areaIndex (2,4,8),true,(158709/500000)⟩⟩, .regular ⟨.polynomial 26,[38, 15, 34],⟨areaIndex (2,5,9),true,(395647/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[245, 16, 17],⟨areaIndex (2,8,9),true,(158867/500000)⟩⟩, .regular ⟨.polynomial 28,[240, 22, 235],⟨areaIndex (3,5,7),true,(69251/200000)⟩⟩,
   .regular ⟨.polynomial 29,[238, 22, 236],⟨areaIndex (4,5,7),true,(158709/500000)⟩⟩, .regular ⟨.polynomial 55,[205, 19, 7, 42, 28],⟨areaIndex (0,2,7),true,(19283/200000)⟩⟩,
   .regular ⟨.polynomial 31,[269, 255, 266, 50, 207],⟨areaIndex (1,2,3),true,(122779/1000000)⟩⟩, .regular ⟨.polynomial 32,[51, 5, 256, 255, 206],⟨areaIndex (2,4,9),true,(125679/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 249, 37, 9, 231],⟨areaIndex (0,3,4),true,(133993/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 5, 266, 261, 232],⟨areaIndex (2,3,7),true,(108117/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(108117/1000000)⟩, ⟨areaIndex (0,3,4),true,(133993/1000000)⟩, ⟨areaIndex (2,4,9),true,(125679/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(122779/1000000)⟩, ⟨areaIndex (0,2,7),true,(19283/200000)⟩, ⟨areaIndex (4,5,7),true,(158709/500000)⟩,
   ⟨areaIndex (3,5,7),true,(69251/200000)⟩, ⟨areaIndex (2,8,9),true,(158867/500000)⟩, ⟨areaIndex (2,5,9),true,(395647/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(158709/500000)⟩, ⟨areaIndex (2,3,8),false,(139681/200000)⟩, ⟨areaIndex (1,3,4),true,(39269/125000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 36,[258, 249, 2, 251, 32],⟨areaIndex (2,3,4),true,(31509/250000)⟩⟩, .regular ⟨.polynomial 36,[259, 250, 3, 252, 208],⟨areaIndex (4,5,9),true,(124559/500000)⟩⟩,
   .regular ⟨.polynomial 38,[269, 7, 267, 8, 21],⟨areaIndex (1,5,7),true,(241357/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 252, 52, 262, 214],⟨areaIndex (0,3,9),true,(78521/500000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 280, 255, 21, 18, 282, 236],⟨areaIndex (0,3,8),true,(123411/1000000)⟩⟩, .regular ⟨.polynomial 42,[247, 8, 258, 19, 21, 272, 42],⟨areaIndex (2,5,7),true,(30979/250000)⟩⟩,
   .regular ⟨.polynomial 54,[255, 278, 8, 273, 265, 271, 213],⟨areaIndex (1,7,9),true,(3789/40000)⟩⟩, .regular ⟨.polynomial 57,[8, 15, 256, 217, 3, 265, 216],⟨areaIndex (0,4,9),true,(207219/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[29, 218, 283, 270, 4, 2, 41],⟨areaIndex (0,3,7),true,(30411/200000)⟩⟩, .regular ⟨.polynomial 44,[20, 251, 274, 256, 276, 253, 28],⟨areaIndex (1,5,8),true,(181889/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[272, 285, 49, 34, 220, 31, 249],⟨areaIndex (5,7,9),true,(150543/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 0, 262, 35, 269, 32, 220],⟨areaIndex (4,7,9),true,(116487/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(116487/1000000)⟩, ⟨areaIndex (5,7,9),true,(150543/1000000)⟩, ⟨areaIndex (1,5,8),true,(181889/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(30411/200000)⟩, ⟨areaIndex (0,4,9),true,(207219/1000000)⟩, ⟨areaIndex (1,7,9),true,(3789/40000)⟩,
   ⟨areaIndex (2,5,7),true,(30979/250000)⟩, ⟨areaIndex (0,3,8),true,(123411/1000000)⟩, ⟨areaIndex (0,3,9),true,(78521/500000)⟩,
   ⟨areaIndex (1,5,7),true,(241357/1000000)⟩, ⟨areaIndex (4,5,9),true,(124559/500000)⟩, ⟨areaIndex (2,3,4),true,(31509/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 13,[34, 3, 279],⟨areaIndex (0,1,3),true,(383339/1000000)⟩⟩, .regular ⟨.polynomial 56,[17, 288, 37],⟨areaIndex (0,2,9),true,(311519/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 290, 261],⟨areaIndex (0,3,5),true,(309411/1000000)⟩⟩, .regular ⟨.polynomial 47,[248, 282, 12],⟨areaIndex (3,5,7),false,(327907/500000)⟩⟩,
   .regular ⟨.polynomial 15,[249, 6, 263],⟨areaIndex (1,3,8),false,(357641/500000)⟩⟩, .regular ⟨.polynomial 49,[17, 270, 46],⟨areaIndex (2,3,8),true,(90343/250000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 42, 7],⟨areaIndex (2,5,9),true,(396563/1000000)⟩⟩, .regular ⟨.polynomial 51,[17],⟨areaIndex (2,5,9),false,(375441/500000)⟩⟩,
   .regular ⟨.polynomial 51,[1],⟨areaIndex (4,5,9),false,(603437/1000000)⟩⟩, .regular ⟨.polynomial 19,[20],⟨areaIndex (2,4,5),false,(218491/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[262, 15, 297, 44, 23, 33, 271],⟨areaIndex (3,4,7),true,(64213/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[263, 16, 298, 45, 18, 50, 43],⟨areaIndex (3,7,8),true,(161067/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(161067/1000000)⟩, ⟨areaIndex (3,4,7),true,(64213/500000)⟩, ⟨areaIndex (2,4,5),false,(218491/250000)⟩,
   ⟨areaIndex (4,5,9),false,(603437/1000000)⟩, ⟨areaIndex (2,5,9),false,(375441/500000)⟩, ⟨areaIndex (2,5,9),true,(396563/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(90343/250000)⟩, ⟨areaIndex (1,3,8),false,(357641/500000)⟩, ⟨areaIndex (3,5,7),false,(327907/500000)⟩,
   ⟨areaIndex (0,3,5),true,(309411/1000000)⟩, ⟨areaIndex (0,2,9),true,(311519/1000000)⟩, ⟨areaIndex (0,1,3),true,(383339/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[263, 24, 15, 28, 302, 33, 274],⟨areaIndex (4,7,8),true,(131753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[260, 269, 301, 303, 12, 36, 39],⟨areaIndex (1,3,8),true,(370563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[261, 270, 302, 304, 48, 291, 23],⟨areaIndex (1,7,8),true,(116209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[262, 271, 303, 305, 302, 15, 16],⟨areaIndex (7,8,9),true,(12839/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[11, 4, 1, 295, 298, 287, 35],⟨areaIndex (2,7,9),true,(122219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[238, 276, 45, 11, 28, 7],⟨areaIndex (2,4,8),false,(82113/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[40, 6, 283, 30, 319, 17, 47],⟨areaIndex (0,1,7),true,(17369/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 36, 25, 288, 290, 280, 196],⟨areaIndex (3,7,9),true,(21711/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 276, 48, 41, 291, 281, 197],⟨areaIndex (3,8,9),true,(146093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 8, 286, 290, 240, 48],⟨areaIndex (3,4,7),false,(127773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[14, 23, 5, 28, 244, 20],⟨areaIndex (0,2,7),true,(96821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[19, 277, 11, 282, 22, 323, 4],⟨areaIndex (0,1,8),true,(8793/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(8793/62500)⟩, ⟨areaIndex (0,2,7),true,(96821/1000000)⟩, ⟨areaIndex (3,4,7),false,(127773/500000)⟩,
   ⟨areaIndex (3,8,9),true,(146093/1000000)⟩, ⟨areaIndex (3,7,9),true,(21711/200000)⟩, ⟨areaIndex (0,1,7),true,(17369/125000)⟩,
   ⟨areaIndex (2,4,8),false,(82113/125000)⟩, ⟨areaIndex (2,7,9),true,(122219/1000000)⟩, ⟨areaIndex (7,8,9),true,(12839/125000)⟩,
   ⟨areaIndex (1,7,8),true,(116209/1000000)⟩, ⟨areaIndex (1,3,8),true,(370563/1000000)⟩, ⟨areaIndex (4,7,8),true,(131753/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[20, 278, 12, 283, 298, 30],⟨areaIndex (2,5,8),true,(115987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[21, 279, 13, 284, 245, 3],⟨areaIndex (3,4,8),false,(63863/250000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 280],⟨areaIndex (1,3,5),true,(716059/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 30, 306],⟨areaIndex (0,1,3),true,(384007/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 315, 11],⟨areaIndex (0,2,9),true,(7801/25000)⟩⟩, .regular ⟨.polynomial 24,[308, 306, 18],⟨areaIndex (1,3,4),true,(157213/500000)⟩⟩,
   .regular ⟨.polynomial 1,[251, 5, 289],⟨areaIndex (2,3,8),false,(698013/1000000)⟩⟩, .regular ⟨.polynomial 25,[300, 296, 18],⟨areaIndex (2,4,8),true,(317753/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[38, 15, 33],⟨areaIndex (2,5,9),true,(198339/500000)⟩⟩, .regular ⟨.polynomial 27,[298, 16, 17],⟨areaIndex (2,8,9),true,(317931/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[293, 22, 288],⟨areaIndex (3,5,7),true,(347067/1000000)⟩⟩, .regular ⟨.polynomial 29,[291, 22, 289],⟨areaIndex (4,5,7),true,(317753/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(317753/1000000)⟩, ⟨areaIndex (3,5,7),true,(347067/1000000)⟩, ⟨areaIndex (2,8,9),true,(317931/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(198339/500000)⟩, ⟨areaIndex (2,4,8),true,(317753/1000000)⟩, ⟨areaIndex (2,3,8),false,(698013/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(157213/500000)⟩, ⟨areaIndex (0,2,9),true,(7801/25000)⟩, ⟨areaIndex (0,1,3),true,(384007/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(716059/1000000)⟩, ⟨areaIndex (3,4,8),false,(63863/250000)⟩, ⟨areaIndex (2,5,8),true,(115987/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 55,[258, 19, 7, 42, 28],⟨areaIndex (0,2,7),true,(96907/1000000)⟩⟩, .regular ⟨.polynomial 31,[322, 308, 319, 48, 260],⟨areaIndex (1,2,3),true,(123099/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[49, 5, 309, 308, 259],⟨areaIndex (2,4,9),true,(126281/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 302, 36, 9, 284],⟨areaIndex (0,3,4),true,(134319/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 5, 319, 314, 285],⟨areaIndex (2,3,7),true,(10833/100000)⟩⟩, .regular ⟨.polynomial 36,[311, 302, 2, 304, 32],⟨areaIndex (2,3,4),true,(126419/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[312, 303, 3, 305, 261],⟨areaIndex (4,5,9),true,(249301/1000000)⟩⟩, .regular ⟨.polynomial 38,[322, 7, 320, 8, 21],⟨areaIndex (1,5,7),true,(48389/200000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 305, 48, 315, 267],⟨areaIndex (0,3,9),true,(78907/500000)⟩⟩, .regular ⟨.polynomial 10,[15, 333, 308, 21, 18, 335, 289],⟨areaIndex (0,3,8),true,(2471/20000)⟩⟩,
   .regular ⟨.polynomial 42,[300, 8, 311, 19, 21, 325, 41],⟨areaIndex (2,5,7),true,(62093/500000)⟩⟩, .regular ⟨.polynomial 54,[308, 331, 8, 326, 318, 324, 266],⟨areaIndex (1,7,9),true,(23727/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(23727/250000)⟩, ⟨areaIndex (2,5,7),true,(62093/500000)⟩, ⟨areaIndex (0,3,8),true,(2471/20000)⟩,
   ⟨areaIndex (0,3,9),true,(78907/500000)⟩, ⟨areaIndex (1,5,7),true,(48389/200000)⟩, ⟨areaIndex (4,5,9),true,(249301/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(126419/1000000)⟩, ⟨areaIndex (2,3,7),true,(10833/100000)⟩, ⟨areaIndex (0,3,4),true,(134319/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(126281/1000000)⟩, ⟨areaIndex (1,2,3),true,(123099/1000000)⟩, ⟨areaIndex (0,2,7),true,(96907/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 57,[8, 15, 309, 270, 3, 318, 269],⟨areaIndex (0,4,9),true,(41621/200000)⟩⟩, .regular ⟨.polynomial 43,[29, 271, 336, 323, 4, 2, 41],⟨areaIndex (0,3,7),true,(15239/100000)⟩⟩,
   .regular ⟨.polynomial 44,[20, 304, 327, 309, 329, 306, 28],⟨areaIndex (1,5,8),true,(91059/500000)⟩⟩, .regular ⟨.polynomial 45,[325, 338, 48, 34, 273, 31, 302],⟨areaIndex (5,7,9),true,(150641/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 0, 315, 35, 322, 32, 273],⟨areaIndex (4,7,9),true,(11659/100000)⟩⟩, .regular ⟨.polynomial 13,[34, 3, 332],⟨areaIndex (0,1,3),true,(192171/500000)⟩⟩,
   .regular ⟨.polynomial 56,[17, 341, 37],⟨areaIndex (0,2,9),true,(156063/500000)⟩⟩, .regular ⟨.polynomial 14,[9, 343, 314],⟨areaIndex (0,3,5),true,(6191/20000)⟩⟩,
   .regular ⟨.polynomial 47,[301, 335, 12],⟨areaIndex (3,5,7),false,(327613/500000)⟩⟩, .regular ⟨.polynomial 15,[302, 6, 316],⟨areaIndex (1,3,8),false,(715053/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 323, 46],⟨areaIndex (2,3,8),true,(362397/1000000)⟩⟩, .regular ⟨.polynomial 50,[12, 42, 7],⟨areaIndex (2,5,9),true,(198523/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(198523/500000)⟩, ⟨areaIndex (2,3,8),true,(362397/1000000)⟩, ⟨areaIndex (1,3,8),false,(715053/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(327613/500000)⟩, ⟨areaIndex (0,3,5),true,(6191/20000)⟩, ⟨areaIndex (0,2,9),true,(156063/500000)⟩,
   ⟨areaIndex (0,1,3),true,(192171/500000)⟩, ⟨areaIndex (4,7,9),true,(11659/100000)⟩, ⟨areaIndex (5,7,9),true,(150641/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(91059/500000)⟩, ⟨areaIndex (0,3,7),true,(15239/100000)⟩, ⟨areaIndex (0,4,9),true,(41621/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 51,[17],⟨areaIndex (2,5,9),false,(750699/1000000)⟩⟩, .regular ⟨.polynomial 51,[1],⟨areaIndex (4,5,9),false,(301477/500000)⟩⟩,
   .regular ⟨.polynomial 19,[20],⟨areaIndex (2,4,5),false,(873581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[315, 15, 350, 44, 23, 33, 324],⟨areaIndex (3,4,7),true,(128519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[316, 16, 351, 45, 18, 50, 43],⟨areaIndex (3,7,8),true,(161373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[316, 24, 15, 28, 355, 33, 327],⟨areaIndex (4,7,8),true,(16487/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[313, 322, 354, 356, 12, 36, 39],⟨areaIndex (1,3,8),true,(74189/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[314, 323, 355, 357, 48, 344, 23],⟨areaIndex (1,7,8),true,(2909/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[315, 324, 356, 358, 355, 15, 16],⟨areaIndex (7,8,9),true,(6421/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[11, 4, 1, 348, 351, 340, 35],⟨areaIndex (2,7,9),true,(61127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[291, 329, 45, 11, 28, 7],⟨areaIndex (2,4,8),false,(10252/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[40, 6, 336, 30, 372, 17, 47],⟨areaIndex (0,1,7),true,(69609/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(69609/500000)⟩, ⟨areaIndex (2,4,8),false,(10252/15625)⟩, ⟨areaIndex (2,7,9),true,(61127/500000)⟩,
   ⟨areaIndex (7,8,9),true,(6421/62500)⟩, ⟨areaIndex (1,7,8),true,(2909/25000)⟩, ⟨areaIndex (1,3,8),true,(74189/200000)⟩,
   ⟨areaIndex (4,7,8),true,(16487/125000)⟩, ⟨areaIndex (3,7,8),true,(161373/1000000)⟩, ⟨areaIndex (3,4,7),true,(128519/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(873581/1000000)⟩, ⟨areaIndex (4,5,9),false,(301477/500000)⟩, ⟨areaIndex (2,5,9),false,(750699/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 36, 25, 341, 343, 333, 249],⟨areaIndex (3,7,9),true,(54281/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 329, 48, 41, 344, 334, 250],⟨areaIndex (3,8,9),true,(146173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 8, 339, 343, 293, 48],⟨areaIndex (3,4,7),false,(255463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[14, 23, 5, 28, 297, 20],⟨areaIndex (0,2,7),true,(9707/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[19, 330, 11, 335, 22, 376, 4],⟨areaIndex (0,1,8),true,(140911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[20, 331, 12, 336, 351, 30],⟨areaIndex (2,5,8),true,(116129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[21, 332, 13, 337, 298, 3],⟨areaIndex (3,4,8),false,(51079/200000)⟩⟩, .regular ⟨.polynomial 20,[11, 333],⟨areaIndex (1,3,5),true,(71621/100000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 30, 359],⟨areaIndex (0,1,3),true,(12019/31250)⟩⟩, .regular ⟨.polynomial 23,[5, 368, 11],⟨areaIndex (0,2,9),true,(78081/250000)⟩⟩,
   .regular ⟨.polynomial 24,[361, 359, 18],⟨areaIndex (1,3,4),true,(314519/1000000)⟩⟩, .regular ⟨.polynomial 1,[304, 5, 342],⟨areaIndex (2,3,8),false,(697871/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(697871/1000000)⟩, ⟨areaIndex (1,3,4),true,(314519/1000000)⟩, ⟨areaIndex (0,2,9),true,(78081/250000)⟩,
   ⟨areaIndex (0,1,3),true,(12019/31250)⟩, ⟨areaIndex (1,3,5),true,(71621/100000)⟩, ⟨areaIndex (3,4,8),false,(51079/200000)⟩,
   ⟨areaIndex (2,5,8),true,(116129/1000000)⟩, ⟨areaIndex (0,1,8),true,(140911/1000000)⟩, ⟨areaIndex (0,2,7),true,(9707/100000)⟩,
   ⟨areaIndex (3,4,7),false,(255463/1000000)⟩, ⟨areaIndex (3,8,9),true,(146173/1000000)⟩, ⟨areaIndex (3,7,9),true,(54281/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 25,[353, 349, 18],⟨areaIndex (2,4,8),true,(39737/125000)⟩⟩, .regular ⟨.polynomial 26,[38, 15, 33],⟨areaIndex (2,5,9),true,(397081/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[351, 16, 17],⟨areaIndex (2,8,9),true,(31799/100000)⟩⟩, .regular ⟨.polynomial 28,[346, 22, 341],⟨areaIndex (3,5,7),true,(347373/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[344, 22, 342],⟨areaIndex (4,5,7),true,(39737/125000)⟩⟩, .regular ⟨.polynomial 55,[311, 19, 7, 42, 28],⟨areaIndex (0,2,7),true,(97103/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[375, 361, 372, 48, 313],⟨areaIndex (1,2,3),true,(24643/200000)⟩⟩, .regular ⟨.polynomial 32,[49, 5, 362, 361, 312],⟨areaIndex (2,4,9),true,(25301/200000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 355, 36, 9, 337],⟨areaIndex (0,3,4),true,(134449/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 5, 372, 367, 338],⟨areaIndex (2,3,7),true,(108409/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[364, 355, 2, 357, 32],⟨areaIndex (2,3,4),true,(25311/200000)⟩⟩, .regular ⟨.polynomial 36,[365, 356, 3, 358, 314],⟨areaIndex (4,5,9),true,(249369/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(249369/1000000)⟩, ⟨areaIndex (2,3,4),true,(25311/200000)⟩, ⟨areaIndex (2,3,7),true,(108409/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(134449/1000000)⟩, ⟨areaIndex (2,4,9),true,(25301/200000)⟩, ⟨areaIndex (1,2,3),true,(24643/200000)⟩,
   ⟨areaIndex (0,2,7),true,(97103/1000000)⟩, ⟨areaIndex (4,5,7),true,(39737/125000)⟩, ⟨areaIndex (3,5,7),true,(347373/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(31799/100000)⟩, ⟨areaIndex (2,5,9),true,(397081/1000000)⟩, ⟨areaIndex (2,4,8),true,(39737/125000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 38,[375, 7, 373, 8, 21],⟨areaIndex (1,5,7),true,(242187/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 358, 48, 368, 320],⟨areaIndex (0,3,9),true,(158169/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 386, 361, 21, 18, 388, 342],⟨areaIndex (0,3,8),true,(123599/1000000)⟩⟩, .regular ⟨.polynomial 42,[353, 8, 364, 19, 21, 378, 41],⟨areaIndex (2,5,7),true,(124279/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[361, 384, 8, 379, 371, 377, 319],⟨areaIndex (1,7,9),true,(94977/1000000)⟩⟩, .regular ⟨.polynomial 57,[8, 15, 362, 323, 3, 371, 322],⟨areaIndex (0,4,9),true,(208493/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[29, 324, 389, 376, 4, 2, 41],⟨areaIndex (0,3,7),true,(38127/250000)⟩⟩, .regular ⟨.polynomial 44,[20, 357, 380, 362, 382, 359, 28],⟨areaIndex (1,5,8),true,(182211/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[378, 391, 48, 34, 326, 31, 355],⟨areaIndex (5,7,9),true,(75337/500000)⟩⟩, .regular ⟨.polynomial 46,[10, 0, 368, 35, 375, 32, 326],⟨areaIndex (4,7,9),true,(58313/500000)⟩⟩,
   .regular ⟨.polynomial 13,[34, 3, 385],⟨areaIndex (0,1,3),true,(192363/500000)⟩⟩, .regular ⟨.polynomial 56,[17, 394, 37],⟨areaIndex (0,2,9),true,(312357/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(312357/1000000)⟩, ⟨areaIndex (0,1,3),true,(192363/500000)⟩, ⟨areaIndex (4,7,9),true,(58313/500000)⟩,
   ⟨areaIndex (5,7,9),true,(75337/500000)⟩, ⟨areaIndex (1,5,8),true,(182211/1000000)⟩, ⟨areaIndex (0,3,7),true,(38127/250000)⟩,
   ⟨areaIndex (0,4,9),true,(208493/1000000)⟩, ⟨areaIndex (1,7,9),true,(94977/1000000)⟩, ⟨areaIndex (2,5,7),true,(124279/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(123599/1000000)⟩, ⟨areaIndex (0,3,9),true,(158169/1000000)⟩, ⟨areaIndex (1,5,7),true,(242187/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 14,[9, 396, 367],⟨areaIndex (0,3,5),true,(309599/1000000)⟩⟩, .regular ⟨.polynomial 47,[354, 388, 12],⟨areaIndex (3,5,7),false,(81873/125000)⟩⟩,
   .regular ⟨.polynomial 15,[355, 6, 369],⟨areaIndex (1,3,8),false,(8937/12500)⟩⟩, .regular ⟨.polynomial 49,[17, 376, 46],⟨areaIndex (2,3,8),true,(181391/500000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 42, 7],⟨areaIndex (2,5,9),true,(397207/1000000)⟩⟩, .regular ⟨.polynomial 51,[17],⟨areaIndex (2,5,9),false,(750631/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[1],⟨areaIndex (4,5,9),false,(602793/1000000)⟩⟩, .regular ⟨.polynomial 19,[20],⟨areaIndex (2,4,5),false,(174689/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[368, 15, 403, 44, 23, 33, 377],⟨areaIndex (3,4,7),true,(128553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[369, 16, 404, 45, 18, 50, 43],⟨areaIndex (3,7,8),true,(80741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[369, 24, 15, 28, 408, 33, 380],⟨areaIndex (4,7,8),true,(131951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[366, 375, 407, 409, 12, 36, 39],⟨areaIndex (1,3,8),true,(9277/25000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(9277/25000)⟩, ⟨areaIndex (4,7,8),true,(131951/1000000)⟩, ⟨areaIndex (3,7,8),true,(80741/500000)⟩,
   ⟨areaIndex (3,4,7),true,(128553/1000000)⟩, ⟨areaIndex (2,4,5),false,(174689/200000)⟩, ⟨areaIndex (4,5,9),false,(602793/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(750631/1000000)⟩, ⟨areaIndex (2,5,9),true,(397207/1000000)⟩, ⟨areaIndex (2,3,8),true,(181391/500000)⟩,
   ⟨areaIndex (1,3,8),false,(8937/12500)⟩, ⟨areaIndex (3,5,7),false,(81873/125000)⟩, ⟨areaIndex (0,3,5),true,(309599/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[367, 376, 408, 410, 48, 397, 23],⟨areaIndex (1,7,8),true,(116421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[368, 377, 409, 411, 408, 15, 16],⟨areaIndex (7,8,9),true,(12843/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[11, 4, 1, 401, 404, 393, 35],⟨areaIndex (2,7,9),true,(61133/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[344, 382, 45, 11, 28, 7],⟨areaIndex (2,4,8),false,(13117/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[40, 6, 389, 30, 425, 17, 47],⟨areaIndex (0,1,7),true,(69659/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 36, 25, 394, 396, 386, 302],⟨areaIndex (3,7,9),true,(21713/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 382, 48, 41, 397, 387, 303],⟨areaIndex (3,8,9),true,(29241/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[3, 8, 392, 396, 346, 48],⟨areaIndex (3,4,7),false,(127717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[14, 23, 5, 28, 350, 20],⟨areaIndex (0,2,7),true,(2429/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[19, 383, 11, 388, 22, 429, 4],⟨areaIndex (0,1,8),true,(70499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[20, 384, 12, 389, 404, 30],⟨areaIndex (2,5,8),true,(23237/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[21, 385, 13, 390, 351, 3],⟨areaIndex (3,4,8),false,(63843/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(63843/250000)⟩, ⟨areaIndex (2,5,8),true,(23237/200000)⟩, ⟨areaIndex (0,1,8),true,(70499/500000)⟩,
   ⟨areaIndex (0,2,7),true,(2429/25000)⟩, ⟨areaIndex (3,4,7),false,(127717/500000)⟩, ⟨areaIndex (3,8,9),true,(29241/200000)⟩,
   ⟨areaIndex (3,7,9),true,(21713/200000)⟩, ⟨areaIndex (0,1,7),true,(69659/500000)⟩, ⟨areaIndex (2,4,8),false,(13117/20000)⟩,
   ⟨areaIndex (2,7,9),true,(61133/500000)⟩, ⟨areaIndex (7,8,9),true,(12843/125000)⟩, ⟨areaIndex (1,7,8),true,(116421/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 20,[11, 386],⟨areaIndex (1,3,5),true,(716271/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 30, 412],⟨areaIndex (0,1,3),true,(192413/500000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 421, 11],⟨areaIndex (0,2,9),true,(156213/500000)⟩⟩, .regular ⟨.polynomial 24,[414, 412, 18],⟨areaIndex (1,3,4),true,(314553/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[357, 5, 395],⟨areaIndex (2,3,8),false,(139563/200000)⟩⟩, .regular ⟨.polynomial 25,[406, 402, 18],⟨areaIndex (2,4,8),true,(317951/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[38, 15, 33],⟨areaIndex (2,5,9),true,(397219/1000000)⟩⟩, .regular ⟨.polynomial 27,[404, 16, 17],⟨areaIndex (2,8,9),true,(31801/100000)⟩⟩,
   .regular ⟨.polynomial 28,[399, 22, 394],⟨areaIndex (3,5,7),true,(173741/500000)⟩⟩, .regular ⟨.polynomial 29,[397, 22, 395],⟨areaIndex (4,5,7),true,(317951/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[364, 19, 7, 42, 28],⟨areaIndex (0,2,7),true,(97171/1000000)⟩⟩, .regular ⟨.polynomial 31,[428, 414, 425, 48, 366],⟨areaIndex (1,2,3),true,(15407/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(15407/125000)⟩, ⟨areaIndex (0,2,7),true,(97171/1000000)⟩, ⟨areaIndex (4,5,7),true,(317951/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(173741/500000)⟩, ⟨areaIndex (2,8,9),true,(31801/100000)⟩, ⟨areaIndex (2,5,9),true,(397219/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(317951/1000000)⟩, ⟨areaIndex (2,3,8),false,(139563/200000)⟩, ⟨areaIndex (1,3,4),true,(314553/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(156213/500000)⟩, ⟨areaIndex (0,1,3),true,(192413/500000)⟩, ⟨areaIndex (1,3,5),true,(716271/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 32,[49, 5, 415, 414, 365],⟨areaIndex (2,4,9),true,(15823/125000)⟩⟩, .regular ⟨.polynomial 33,[11, 408, 36, 9, 390],⟨areaIndex (0,3,4),true,(4203/31250)⟩⟩,
   .regular ⟨.polynomial 34,[2, 5, 425, 420, 391],⟨areaIndex (2,3,7),true,(108437/1000000)⟩⟩, .regular ⟨.polynomial 36,[417, 408, 2, 410, 32],⟨areaIndex (2,3,4),true,(126601/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[418, 409, 3, 411, 367],⟨areaIndex (4,5,9),true,(249393/1000000)⟩⟩, .regular ⟨.polynomial 38,[428, 7, 426, 8, 21],⟨areaIndex (1,5,7),true,(121137/500000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 411, 48, 421, 373],⟨areaIndex (0,3,9),true,(79159/500000)⟩⟩, .regular ⟨.polynomial 10,[15, 439, 414, 21, 18, 441, 395],⟨areaIndex (0,3,8),true,(61809/500000)⟩⟩,
   .regular ⟨.polynomial 42,[406, 8, 417, 19, 21, 431, 41],⟨areaIndex (2,5,7),true,(31079/250000)⟩⟩, .regular ⟨.polynomial 54,[414, 437, 8, 432, 424, 430, 372],⟨areaIndex (1,7,9),true,(95001/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 15, 415, 376, 3, 424, 375],⟨areaIndex (0,4,9),true,(26081/125000)⟩⟩, .regular ⟨.polynomial 43,[29, 377, 442, 429, 4, 2, 41],⟨areaIndex (0,3,7),true,(30511/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(30511/200000)⟩, ⟨areaIndex (0,4,9),true,(26081/125000)⟩, ⟨areaIndex (1,7,9),true,(95001/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(31079/250000)⟩, ⟨areaIndex (0,3,8),true,(61809/500000)⟩, ⟨areaIndex (0,3,9),true,(79159/500000)⟩,
   ⟨areaIndex (1,5,7),true,(121137/500000)⟩, ⟨areaIndex (4,5,9),true,(249393/1000000)⟩, ⟨areaIndex (2,3,4),true,(126601/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(108437/1000000)⟩, ⟨areaIndex (0,3,4),true,(4203/31250)⟩, ⟨areaIndex (2,4,9),true,(15823/125000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 44,[20, 410, 433, 415, 435, 412, 28],⟨areaIndex (1,5,8),true,(45561/250000)⟩⟩, .regular ⟨.polynomial 45,[431, 444, 48, 34, 379, 31, 408],⟨areaIndex (5,7,9),true,(75343/500000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 0, 421, 35, 428, 32, 379],⟨areaIndex (4,7,9),true,(116639/1000000)⟩⟩, .regular ⟨.polynomial 13,[34, 3, 438],⟨areaIndex (0,1,3),true,(384873/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[17, 447, 37],⟨areaIndex (0,2,9),true,(312437/1000000)⟩⟩, .regular ⟨.polynomial 14,[9, 449, 420],⟨areaIndex (0,3,5),true,(154809/500000)⟩⟩,
   .regular ⟨.polynomial 47,[407, 441, 12],⟨areaIndex (3,5,7),false,(654897/1000000)⟩⟩, .regular ⟨.polynomial 15,[408, 6, 422],⟨areaIndex (1,3,8),false,(714927/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 429, 46],⟨areaIndex (2,3,8),true,(362919/1000000)⟩⟩, .regular ⟨.polynomial 50,[12, 42, 7],⟨areaIndex (2,5,9),true,(99317/250000)⟩⟩,
   .regular ⟨.polynomial 51,[17],⟨areaIndex (2,5,9),false,(750607/1000000)⟩⟩, .regular ⟨.polynomial 51,[1],⟨areaIndex (4,5,9),false,(150683/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(150683/250000)⟩, ⟨areaIndex (2,5,9),false,(750607/1000000)⟩, ⟨areaIndex (2,5,9),true,(99317/250000)⟩,
   ⟨areaIndex (2,3,8),true,(362919/1000000)⟩, ⟨areaIndex (1,3,8),false,(714927/1000000)⟩, ⟨areaIndex (3,5,7),false,(654897/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(154809/500000)⟩, ⟨areaIndex (0,2,9),true,(312437/1000000)⟩, ⟨areaIndex (0,1,3),true,(384873/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(116639/1000000)⟩, ⟨areaIndex (5,7,9),true,(75343/500000)⟩, ⟨areaIndex (1,5,8),true,(45561/250000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 19,[20],⟨areaIndex (2,4,5),false,(873399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[421, 15, 456, 44, 23, 33, 430],⟨areaIndex (3,4,7),true,(64283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[422, 16, 457, 45, 18, 50, 43],⟨areaIndex (3,7,8),true,(161523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[422, 24, 15, 28, 461, 33, 433],⟨areaIndex (4,7,8),true,(131973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[419, 428, 460, 462, 12, 36, 39],⟨areaIndex (1,3,8),true,(371131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[420, 429, 461, 463, 48, 450, 23],⟨areaIndex (1,7,8),true,(116443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[421, 430, 462, 464, 461, 15, 16],⟨areaIndex (7,8,9),true,(102747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[11, 4, 1, 454, 457, 446, 35],⟨areaIndex (2,7,9),true,(12227/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[397, 435, 45, 11, 28, 7],⟨areaIndex (2,4,8),false,(655747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[40, 6, 442, 30, 478, 17, 47],⟨areaIndex (0,1,7),true,(139357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[9, 434, 47, 40, 449, 439, 355],⟨areaIndex (3,8,9),true,(146217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[2, 7, 444, 448, 398, 47],⟨areaIndex (3,4,7),false,(127711/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(127711/500000)⟩, ⟨areaIndex (3,8,9),true,(146217/1000000)⟩, ⟨areaIndex (0,1,7),true,(139357/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(655747/1000000)⟩, ⟨areaIndex (2,7,9),true,(12227/100000)⟩, ⟨areaIndex (7,8,9),true,(102747/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(116443/1000000)⟩, ⟨areaIndex (1,3,8),true,(371131/1000000)⟩, ⟨areaIndex (4,7,8),true,(131973/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(161523/1000000)⟩, ⟨areaIndex (3,4,7),true,(64283/500000)⟩, ⟨areaIndex (2,4,5),false,(873399/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[13, 22, 4, 27, 402, 19],⟨areaIndex (0,2,7),true,(97193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[18, 435, 10, 440, 21, 481, 3],⟨areaIndex (0,1,8),true,(141031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[19, 436, 11, 441, 456, 29],⟨areaIndex (2,5,8),true,(58103/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[20, 437, 12, 442, 403, 3],⟨areaIndex (3,4,8),false,(63841/250000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 438],⟨areaIndex (1,3,5),true,(716293/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 29, 464],⟨areaIndex (0,1,3),true,(24057/62500)⟩⟩,
   .regular ⟨.polynomial 23,[5, 473, 10],⟨areaIndex (0,2,9),true,(312463/1000000)⟩⟩, .regular ⟨.polynomial 24,[466, 464, 17],⟨areaIndex (1,3,4),true,(157283/500000)⟩⟩,
   .regular ⟨.polynomial 1,[409, 5, 447],⟨areaIndex (2,3,8),false,(348897/500000)⟩⟩, .regular ⟨.polynomial 25,[458, 454, 17],⟨areaIndex (2,4,8),true,(317973/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[37, 14, 32],⟨areaIndex (2,5,9),true,(49659/125000)⟩⟩, .regular ⟨.polynomial 27,[456, 15, 16],⟨areaIndex (2,8,9),true,(318017/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(318017/1000000)⟩, ⟨areaIndex (2,5,9),true,(49659/125000)⟩, ⟨areaIndex (2,4,8),true,(317973/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(348897/500000)⟩, ⟨areaIndex (1,3,4),true,(157283/500000)⟩, ⟨areaIndex (0,2,9),true,(312463/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(24057/62500)⟩, ⟨areaIndex (1,3,5),true,(716293/1000000)⟩, ⟨areaIndex (3,4,8),false,(63841/250000)⟩,
   ⟨areaIndex (2,5,8),true,(58103/500000)⟩, ⟨areaIndex (0,1,8),true,(141031/1000000)⟩, ⟨areaIndex (0,2,7),true,(97193/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 28,[451, 21, 446],⟨areaIndex (3,5,7),true,(347523/1000000)⟩⟩, .regular ⟨.polynomial 29,[449, 21, 447],⟨areaIndex (4,5,7),true,(317973/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[416, 18, 7, 41, 27],⟨areaIndex (0,2,7),true,(97197/1000000)⟩⟩, .regular ⟨.polynomial 31,[480, 466, 477, 47, 418],⟨areaIndex (1,2,3),true,(12327/100000)⟩⟩,
   .regular ⟨.polynomial 32,[48, 5, 467, 466, 417],⟨areaIndex (2,4,9),true,(126611/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 460, 35, 9, 442],⟨areaIndex (0,3,4),true,(67257/500000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 5, 477, 472, 443],⟨areaIndex (2,3,7),true,(108447/1000000)⟩⟩, .regular ⟨.polynomial 36,[469, 460, 2, 462, 31],⟨areaIndex (2,3,4),true,(63309/500000)⟩⟩,
   .regular ⟨.polynomial 38,[479, 6, 477, 7, 20],⟨areaIndex (1,5,7),true,(242309/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 462, 46, 472, 424],⟨areaIndex (0,3,9),true,(19797/125000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 490, 465, 20, 17, 492, 446],⟨areaIndex (0,3,8),true,(989/8000)⟩⟩, .regular ⟨.polynomial 42,[457, 7, 468, 18, 20, 482, 39],⟨areaIndex (2,5,7),true,(124329/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(124329/1000000)⟩, ⟨areaIndex (0,3,8),true,(989/8000)⟩, ⟨areaIndex (0,3,9),true,(19797/125000)⟩,
   ⟨areaIndex (1,5,7),true,(242309/1000000)⟩, ⟨areaIndex (2,3,4),true,(63309/500000)⟩, ⟨areaIndex (2,3,7),true,(108447/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(67257/500000)⟩, ⟨areaIndex (2,4,9),true,(126611/1000000)⟩, ⟨areaIndex (1,2,3),true,(12327/100000)⟩,
   ⟨areaIndex (0,2,7),true,(97197/1000000)⟩, ⟨areaIndex (4,5,7),true,(317973/1000000)⟩, ⟨areaIndex (3,5,7),true,(347523/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 54,[465, 488, 7, 483, 475, 481, 423],⟨areaIndex (1,7,9),true,(95009/1000000)⟩⟩, .regular ⟨.polynomial 43,[79, 427, 492, 479, 3, 1, 38],⟨areaIndex (0,3,7),true,(152573/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 460, 483, 465, 485, 462, 26],⟨areaIndex (1,5,8),true,(182257/1000000)⟩⟩, .regular ⟨.polynomial 45,[481, 494, 45, 31, 429, 81, 458],⟨areaIndex (5,7,9),true,(15069/100000)⟩⟩,
   .regular ⟨.polynomial 13,[30, 2, 487],⟨areaIndex (0,1,3),true,(38493/100000)⟩⟩, .regular ⟨.polynomial 47,[454, 488, 8],⟨areaIndex (3,5,7),false,(327431/500000)⟩⟩,
   .regular ⟨.polynomial 15,[455, 3, 469],⟨areaIndex (1,3,8),false,(357457/500000)⟩⟩, .regular ⟨.polynomial 49,[12, 476, 40],⟨areaIndex (2,3,8),true,(36297/100000)⟩⟩,
   .regular ⟨.polynomial 19,[12],⟨areaIndex (2,4,5),false,(436691/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[465, 8, 500, 35, 15, 25, 474],⟨areaIndex (3,4,7),true,(12857/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[466, 9, 501, 36, 11, 41, 35],⟨areaIndex (3,7,8),true,(80769/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[466, 16, 9, 20, 505, 25, 477],⟨areaIndex (4,7,8),true,(131981/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(131981/1000000)⟩, ⟨areaIndex (3,7,8),true,(80769/500000)⟩, ⟨areaIndex (3,4,7),true,(12857/100000)⟩,
   ⟨areaIndex (2,4,5),false,(436691/500000)⟩, ⟨areaIndex (2,3,8),true,(36297/100000)⟩, ⟨areaIndex (1,3,8),false,(357457/500000)⟩,
   ⟨areaIndex (3,5,7),false,(327431/500000)⟩, ⟨areaIndex (0,1,3),true,(38493/100000)⟩, ⟨areaIndex (5,7,9),true,(15069/100000)⟩,
   ⟨areaIndex (1,5,8),true,(182257/1000000)⟩, ⟨areaIndex (0,3,7),true,(152573/1000000)⟩, ⟨areaIndex (1,7,9),true,(95009/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[463, 472, 504, 506, 7, 28, 31],⟨areaIndex (1,3,8),true,(7423/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[464, 473, 505, 507, 39, 494, 16],⟨areaIndex (1,7,8),true,(29113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 3, 0, 497, 500, 489, 26],⟨areaIndex (2,7,9),true,(122271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[440, 478, 36, 7, 19, 6],⟨areaIndex (2,4,8),false,(163927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[31, 5, 485, 21, 521, 11, 38],⟨areaIndex (0,1,7),true,(34843/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[8, 477, 38, 31, 492, 482, 398],⟨areaIndex (3,8,9),true,(73111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[2, 6, 487, 491, 441, 38],⟨areaIndex (3,4,7),false,(127709/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[13, 477, 8, 482, 14, 523, 2],⟨areaIndex (0,1,8),true,(141043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[14, 478, 9, 483, 498, 20],⟨areaIndex (2,5,8),true,(58107/500000)⟩⟩, .regular ⟨.polynomial 20,[7, 479],⟨areaIndex (1,3,5),true,(358151/500000)⟩⟩,
   .regular ⟨.polynomial 24,[505, 503, 12],⟨areaIndex (1,3,4),true,(31457/100000)⟩⟩, .regular ⟨.polynomial 1,[448, 2, 486],⟨areaIndex (2,3,8),false,(348893/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(348893/500000)⟩, ⟨areaIndex (1,3,4),true,(31457/100000)⟩, ⟨areaIndex (1,3,5),true,(358151/500000)⟩,
   ⟨areaIndex (2,5,8),true,(58107/500000)⟩, ⟨areaIndex (0,1,8),true,(141043/1000000)⟩, ⟨areaIndex (3,4,7),false,(127709/500000)⟩,
   ⟨areaIndex (3,8,9),true,(73111/500000)⟩, ⟨areaIndex (0,1,7),true,(34843/250000)⟩, ⟨areaIndex (2,4,8),false,(163927/250000)⟩,
   ⟨areaIndex (2,7,9),true,(122271/1000000)⟩, ⟨areaIndex (1,7,8),true,(29113/250000)⟩, ⟨areaIndex (1,3,8),true,(7423/20000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 25,[497, 493, 12],⟨areaIndex (2,4,8),true,(317981/1000000)⟩⟩, .regular ⟨.polynomial 26,[25, 10, 21],⟨areaIndex (2,5,9),true,(39729/100000)⟩⟩,
   .regular ⟨.polynomial 28,[489, 15, 484],⟨areaIndex (3,5,7),true,(173769/500000)⟩⟩, .regular ⟨.polynomial 29,[487, 15, 485],⟨areaIndex (4,5,7),true,(317981/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[517, 503, 514, 32, 455],⟨areaIndex (1,2,3),true,(30819/250000)⟩⟩, .regular ⟨.polynomial 32,[33, 3, 504, 503, 454],⟨areaIndex (2,4,9),true,(126621/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 3, 513, 508, 479],⟨areaIndex (2,3,7),true,(108451/1000000)⟩⟩, .regular ⟨.polynomial 38,[514, 3, 512, 4, 12],⟨areaIndex (1,5,7),true,(242321/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 524, 499, 12, 10, 526, 480],⟨areaIndex (0,3,8),true,(30907/250000)⟩⟩, .regular ⟨.polynomial 54,[498, 521, 3, 516, 508, 514, 456],⟨areaIndex (1,7,9),true,(23753/250000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 526, 497],⟨areaIndex (0,3,5),true,(77407/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[491, 1, 526, 18, 2, 22, 17],⟨areaIndex (3,7,8),true,(20193/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(20193/125000)⟩, ⟨areaIndex (0,3,5),true,(77407/250000)⟩, ⟨areaIndex (1,7,9),true,(23753/250000)⟩,
   ⟨areaIndex (0,3,8),true,(30907/250000)⟩, ⟨areaIndex (1,5,7),true,(242321/1000000)⟩, ⟨areaIndex (2,3,7),true,(108451/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(126621/1000000)⟩, ⟨areaIndex (1,2,3),true,(30819/250000)⟩, ⟨areaIndex (4,5,7),true,(317981/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(173769/500000)⟩, ⟨areaIndex (2,5,9),true,(39729/100000)⟩, ⟨areaIndex (2,4,8),true,(317981/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[12, 0, 505, 5, 462, 1, 528],⟨areaIndex (0,5,7),true,(41233/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(41233/250000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(41233/250000)⟩, ⟨areaIndex (1,3,5),true,(358151/500000)⟩, ⟨areaIndex (1,5,7),true,(242321/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(317981/1000000)⟩, ⟨areaIndex (3,5,7),true,(173769/500000)⟩]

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
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppppmStage0
